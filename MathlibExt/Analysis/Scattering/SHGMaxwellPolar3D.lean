/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SHGMaxwellStability3D
public import MathlibExt.Analysis.Scattering.KerrMaxwellPolar3D

/-!
# Green identity, second-order expansion and ± polarization (rung R3 of the SHG line)

Plan: `diffraction-tomography/shg/LEAN_PLAN.md` §4, rung R3. The frozen statement is
`SHGStabThmS` (R0). This file reuses Kerr's Green identity `greenK` (it is generic in the field
and the test field) and adds:

* **Lemma G_S** (`greenS_data`, `norm_greenS_data_le`, `norm_greenS_data_le_of_maxData`): two
  small solutions with the same ω-datum satisfy
  `∫_Q (χ(u₁,u₁) − χ′(u₁′,u₁′))·v₀ = Σ_faces ∫ (ν×∇×(u₂−u₂′))·v₀` for every 2ω test field
  `∇×∇×v₀ = 4k²v₀`. The boundary term in `ν×(u₂ − u₂′)` vanishes because the 2ω data are zero.
* **Lemma E_S** (`lemmaES`): `|∫_Q (χ(u₁,u₁) − χ(v,v))·v₀| ≤ E₂ ρ⁴ sup|v₀|`, from the named input
  `SSharpSize` (`‖u₁ − v‖ ≤ C₃ ρ³` on `Q` for every small solution). `SSharpSize` is discharged by
  R1 (existence with sizes) together with R2 (uniqueness); it is a hypothesis here, never an axiom.
* **Lemma P_S** (`lemmaPS`): with R0's data hypothesis at level `δ = ε⁴` and data `ε(E ± E′)`,
  `|JS χ − JS χ′| ≤ ε² E (1 + (2m)⁴) B`, where `JS χ E E′ v₀ = ∫_Q χ(E,E′)·v₀`. Only the symmetry
  of `χ` in its last two indices is used for the polarization identity
  `χ(a+b,a+b) − χ(a−b,a−b) = 4χ(a,b)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Real Filter Topology

namespace MathlibExt.Analysis.Scattering.SHGMaxwellStability3D

open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.QuadGradForward3D
open MathlibExt.Analysis.Scattering.QuasiTensorForward3D
open MathlibExt.Analysis.Scattering.KerrMaxwellStability3D
open MathlibExt.Analysis.Scattering.KerrMaxwellForward3D

/-! ### Lemma G_S -/

/-- **Lemma G_S, data form.** If `(u₁,u₂)` and `(u₁′,u₂′)` are small solutions for `(χ,χo)` and
`(χ′,χo′)` with the same ω-datum `v`, and `∇×∇×v₀ = 4k²v₀` in `Q`, then
`∫_Q (χ(u₁,u₁) − χ′(u₁′,u₁′))·v₀ = Σ_faces ∫ (ν×∇×(u₂−u₂′))·v₀` (bilinear dot). -/
theorem greenS_data {χ χo χ' χo' : Tens} {k r₀ r₀' : ℝ} {v u₁ u₂ u₁' u₂' v₀ : VF}
    (h : IsSmallSolS χ χo k r₀ v u₁ u₂) (h' : IsSmallSolS χ' χo' k r₀' v u₁' u₂')
    (hv₀ : ContDiffOn ℝ 2 v₀ cubeQc)
    (hH : ∀ x ∈ cubeQ, curlW (curlW v₀) x = ((4 * k ^ 2 : ℝ) : ℂ) • v₀ x) :
    ∫ x in cubeQ, dotC (tAct χ x (u₁ x) (u₁ x) - tAct χ' x (u₁' x) (u₁' x)) (v₀ x) =
      ∑ i : Fin 3,
        ((∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π),
            crossC (curlW (fun x => u₂ x - u₂' x) (Fin.insertNth i π y))
              (v₀ (Fin.insertNth i π y)) i) -
          ∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π),
            crossC (curlW (fun x => u₂ x - u₂' x) (Fin.insertNth i 0 y))
              (v₀ (Fin.insertNth i 0 y)) i) := by
  set w : VF := fun x => u₂ x - u₂' x
  have hw : ContDiffOn ℝ 2 w cubeQc := h.2.1.sub h'.2.1
  have g := greenK hw hv₀
  have hmeas : MeasurableSet cubeQ := isOpen_cubeQ.measurableSet
  have hbulk : ∀ x ∈ cubeQ, dotC (curlW (curlW w) x) (v₀ x) - dotC (w x) (curlW (curlW v₀) x) =
      dotC (tAct χ x (u₁ x) (u₁ x) - tAct χ' x (u₁' x) (u₁' x)) (v₀ x) := by
    intro x hx
    rw [curlW_curlW_sub h.2.1 h'.2.1 (cubeQ_subset_cubeQc hx), hH x hx]
    have e1 : ∀ l, curlW (curlW u₂) x l =
        ((4 * k ^ 2 : ℝ) : ℂ) * u₂ x l + tAct χ x (u₁ x) (u₁ x) l := fun l => by
      have := congrFun (h.2.2.2.1 x hx) l
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
      linear_combination this
    have e2 : ∀ l, curlW (curlW u₂') x l =
        ((4 * k ^ 2 : ℝ) : ℂ) * u₂' x l + tAct χ' x (u₁' x) (u₁' x) l := fun l => by
      have := congrFun (h'.2.2.2.1 x hx) l
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
      linear_combination this
    simp only [dotC, Fin.sum_univ_three, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, e1, e2, w]
    ring
  rw [setIntegral_congr_fun hmeas hbulk] at g
  rw [g]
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
    change u₂ _ j - u₂' _ j = 0
    rw [(h.2.2.2.2.1 _ hx i hxi j hj).2, (h'.2.2.2.2.1 _ hx i hxi j hj).2, sub_self]
  rw [hface π ⟨Real.pi_pos.le, le_rfl⟩ (Or.inr rfl), hface 0 ⟨le_rfl, Real.pi_pos.le⟩ (Or.inl rfl)]

/-- **Lemma G_S, bound.**
`|∫_Q (χ(u₁,u₁) − χ′(u₁′,u₁′))·v₀| ≤ ‖ν×∇×(u₂−u₂′)‖_{L²(∂Q)} ‖ν×v₀‖_{L²(∂Q)}`. -/
theorem norm_greenS_data_le {χ χo χ' χo' : Tens} {k r₀ r₀' : ℝ} {v u₁ u₂ u₁' u₂' v₀ : VF}
    (h : IsSmallSolS χ χo k r₀ v u₁ u₂) (h' : IsSmallSolS χ' χo' k r₀' v u₁' u₂')
    (hv₀ : ContDiffOn ℝ 2 v₀ cubeQc)
    (hH : ∀ x ∈ cubeQ, curlW (curlW v₀) x = ((4 * k ^ 2 : ℝ) : ℂ) • v₀ x) :
    ‖∫ x in cubeQ, dotC (tAct χ x (u₁ x) (u₁ x) - tAct χ' x (u₁' x) (u₁' x)) (v₀ x)‖ ≤
      √(tanCurlSq (fun x => u₂ x - u₂' x)) * √(tanSqV v₀) := by
  rw [greenS_data h h' hv₀ hH]
  set w : VF := fun x => u₂ x - u₂' x
  have hcw : ContinuousOn (curlW w) cubeQc :=
    (differentiableOn_curlW (h.2.1.sub h'.2.1)).continuousOn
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

/-- 2ω data fields (`IsMaxData (2k) v₀`) are admissible test fields in Lemma G_S. -/
theorem norm_greenS_data_le_of_maxData {χ χo χ' χo' : Tens} {k r₀ r₀' : ℝ}
    {v u₁ u₂ u₁' u₂' v₀ : VF}
    (h : IsSmallSolS χ χo k r₀ v u₁ u₂) (h' : IsSmallSolS χ' χo' k r₀' v u₁' u₂')
    (hv₀ : IsMaxData (2 * k) v₀) :
    ‖∫ x in cubeQ, dotC (tAct χ x (u₁ x) (u₁ x) - tAct χ' x (u₁' x) (u₁' x)) (v₀ x)‖ ≤
      √(tanCurlSq (fun x => u₂ x - u₂' x)) * √(tanSqV v₀) :=
  norm_greenS_data_le h h' (hv₀.1.contDiffOn.of_le (by norm_num)) fun x hx => by
    have e : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
    rw [curlW_curlW_eq v₀ hx, hv₀.2 x, e]

/-! ### Tensor algebra -/

/-- `‖χ(A,B)‖ ≤ 9 Λ ‖A‖ ‖B‖` when every entry of `χ` at `x` is at most `Λ` (sup norms). -/
lemma norm_tAct_le {χ : Tens} {x : R3} {Λ : ℝ} (hΛ : ∀ i j l, |χ i j l x| ≤ Λ)
    (A B : Fin 3 → ℂ) : ‖tAct χ x A B‖ ≤ 9 * Λ * ‖A‖ * ‖B‖ := by
  have hΛ0 : 0 ≤ Λ := (abs_nonneg _).trans (hΛ 0 0 0)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  unfold tAct
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j, ‖∑ l, ((χ i j l x : ℝ) : ℂ) * A j * B l‖
      ≤ ∑ _j : Fin 3, ∑ _l : Fin 3, Λ * ‖A‖ * ‖B‖ :=
        Finset.sum_le_sum fun j _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          gcongr
          · exact hΛ i j l
          · exact norm_le_pi_norm A j
          · exact norm_le_pi_norm B l)
    _ = 9 * Λ * ‖A‖ * ‖B‖ := by simp; ring

/-- `χ(a,a) − χ(b,b) = χ(a−b,a) + χ(b,a−b)`. -/
lemma tAct_sq_sub (χ : Tens) (x : R3) (a b : Fin 3 → ℂ) :
    tAct χ x a a - tAct χ x b b = tAct χ x (a - b) a + tAct χ x b (a - b) := by
  funext i
  simp only [tAct, Pi.sub_apply, Pi.add_apply, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

/-- Symmetry in the last two indices makes the contraction symmetric. -/
lemma tAct_comm {χ : Tens} {x : R3} (hs : ∀ i j l, χ i j l x = χ i l j x) (a b : Fin 3 → ℂ) :
    tAct χ x a b = tAct χ x b a := by
  funext i
  unfold tAct
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by rw [hs i l j]; ring

/-- **Polarization.** For `χ` symmetric in its last two indices,
`χ(a+b,a+b) − χ(a−b,a−b) = 4 χ(a,b)`. -/
lemma tAct_polar {χ : Tens} {x : R3} (hs : ∀ i j l, χ i j l x = χ i l j x)
    (a b : Fin 3 → ℂ) :
    tAct χ x (a + b) (a + b) - tAct χ x (a - b) (a - b) = (4 : ℂ) • tAct χ x a b := by
  have h1 : tAct χ x (a + b) (a + b) - tAct χ x (a - b) (a - b) =
      (2 : ℂ) • (tAct χ x a b + tAct χ x b a) := by
    funext i
    simp only [tAct, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
  rw [h1, tAct_comm hs b a, ← two_smul ℂ (tAct χ x a b), smul_smul]
  norm_num

lemma tAct_smul (χ : Tens) (x : R3) (c : ℂ) (a b : Fin 3 → ℂ) :
    tAct χ x (c • a) (c • b) = (c * c) • tAct χ x a b := by
  funext i
  simp only [tAct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

lemma dotC_smul_left (c : ℂ) (a b : Fin 3 → ℂ) : dotC (c • a) b = c * dotC a b := by
  simp only [dotC, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- Every entry of a tensor in the class is bounded by `16 C_W |M|`. -/
lemma abs_le_of_sClass {a M : ℝ} (ha : 0 < a) {χ : Tens} (hχ : SClass a M χ) (x : R3) :
    ∀ i j l, |χ i j l x| ≤ 16 * CW * |M| := fun i j l => abs_le_of_kClass ha (hχ.1 i j l) x

lemma continuous_of_sClass {a M : ℝ} {χ : Tens} (hχ : SClass a M χ) (i j l : Fin 3) :
    Continuous (χ i j l) := (hχ.1 i j l).1.continuous

lemma continuousOn_tAct_dot {χ : Tens} (hχ : ∀ i j l, Continuous (χ i j l)) {f g v₀ : VF}
    (hf : ContinuousOn f cubeQc) (hg : ContinuousOn g cubeQc) (hv : ContinuousOn v₀ cubeQc) :
    ContinuousOn (fun x => dotC (tAct χ x (f x) (g x)) (v₀ x)) cubeQc := by
  have hf' : ∀ j, ContinuousOn (fun x => f x j) cubeQc := fun j =>
    (continuous_apply j).comp_continuousOn hf
  have hg' : ∀ j, ContinuousOn (fun x => g x j) cubeQc := fun j =>
    (continuous_apply j).comp_continuousOn hg
  have hv' : ∀ j, ContinuousOn (fun x => v₀ x j) cubeQc := fun j =>
    (continuous_apply j).comp_continuousOn hv
  have hc : ∀ i j l, ContinuousOn (fun x => ((χ i j l x : ℝ) : ℂ)) cubeQc := fun i j l =>
    (Complex.continuous_ofReal.comp (hχ i j l)).continuousOn
  simp only [dotC, tAct]
  exact continuousOn_finsetSum _ fun i _ => (continuousOn_finsetSum _ fun j _ =>
    continuousOn_finsetSum _ fun l _ => ((hc i j l).mul (hf' j)).mul (hg' l)).mul (hv' i)

lemma integrableOn_tAct_dot {χ : Tens} (hχ : ∀ i j l, Continuous (χ i j l)) {f g v₀ : VF}
    (hf : ContinuousOn f cubeQc) (hg : ContinuousOn g cubeQc) (hv : ContinuousOn v₀ cubeQc) :
    IntegrableOn (fun x => dotC (tAct χ x (f x) (g x)) (v₀ x)) cubeQ :=
  ((continuousOn_tAct_dot hχ hf hg hv).integrableOn_compact isCompact_cubeQc).mono_set
    cubeQ_subset_cubeQc

/-! ### Lemma E_S -/

/-- **The sharp-size input** (discharged by R1 + R2). Below `r₁`, every small solution for a
datum of `C⁴` size `ρ` has `‖u₁ − v‖ ≤ C₃ ρ³` on `Q`. -/
def SSharpSize (a M k r₁ C₃ : ℝ) : Prop :=
  ∀ ρ r₀ : ℝ, 0 ≤ ρ → 0 ≤ r₀ → ρ ≤ r₁ → r₀ ≤ r₁ →
    ∀ χ χo : Tens, SClass a M χ → SClass a M χo → ∀ v : VF, IsMaxData k v → C4LeV v ρ →
      ∀ u₁ u₂ : VF, IsSmallSolS χ χo k r₀ v u₁ u₂ → ∀ x ∈ cubeQ, ‖u₁ x - v x‖ ≤ C₃ * ρ ^ 3

/-- **Lemma E_S (second-order expansion).** Under `SSharpSize` with `r₁ ≤ 1`, for `χ, χo` in the
class, a datum `v` with `‖v‖_{C⁴(Q̄)} ≤ ρ`, a small solution `(u₁,u₂)` and any `v₀` with
`|v₀| ≤ S₀` on `Q`: `|∫_Q (χ(u₁,u₁) − χ(v,v))·v₀| ≤ E₂ ρ⁴ S₀`. -/
theorem lemmaES {a M k r₁ C₃ : ℝ} (ha : 0 < a) (hr₁ : r₁ ≤ 1) (hC₃ : 0 ≤ C₃)
    (hS : SSharpSize a M k r₁ C₃) :
    ∃ E₂ : ℝ, 0 ≤ E₂ ∧ ∀ ρ r₀ : ℝ, 0 ≤ ρ → 0 ≤ r₀ → ρ ≤ r₁ → r₀ ≤ r₁ →
      ∀ χ χo : Tens, SClass a M χ → SClass a M χo → ∀ v : VF, IsMaxData k v → C4LeV v ρ →
        ∀ u₁ u₂ : VF, IsSmallSolS χ χo k r₀ v u₁ u₂ →
          ∀ (v₀ : VF) (S₀ : ℝ), (∀ x ∈ cubeQ, ‖v₀ x‖ ≤ S₀) →
            ‖∫ x in cubeQ, dotC (tAct χ x (u₁ x) (u₁ x) - tAct χ x (v x) (v x)) (v₀ x)‖ ≤
              E₂ * ρ ^ 4 * S₀ := by
  set Λ := 16 * CW * |M|
  have hΛ : 0 ≤ Λ := by have := CW_nonneg; positivity
  set V := volume.real cubeQ
  have hV : 0 ≤ V := measureReal_nonneg
  refine ⟨54 * Λ * C₃ * (1 + C₃) * V, by positivity,
    fun ρ r₀ hρ hr hρ₁ hr₀₁ χ χo hχ hχo v hv hvρ u₁ u₂ hu v₀ S₀ hv₀ => ?_⟩
  have hρ1 : ρ ≤ 1 := hρ₁.trans hr₁
  have hpt : ∀ x ∈ cubeQ, ‖dotC (tAct χ x (u₁ x) (u₁ x) - tAct χ x (v x) (v x)) (v₀ x)‖ ≤
      54 * Λ * C₃ * (1 + C₃) * ρ ^ 4 * S₀ := by
    intro x hx
    have hS0 : 0 ≤ S₀ := (norm_nonneg _).trans (hv₀ x hx)
    have hw := hS ρ r₀ hρ hr hρ₁ hr₀₁ χ χo hχ hχo v hv hvρ u₁ u₂ hu x hx
    have hvx : ‖v x‖ ≤ ρ := norm_le_of_c4LeV hvρ (cubeQ_subset_cubeQc hx)
    have hρ3 : C₃ * ρ ^ 3 ≤ C₃ * ρ := by
      gcongr; nlinarith [pow_le_one₀ hρ hρ1 (n := 2)]
    have hux : ‖u₁ x‖ ≤ (1 + C₃) * ρ := by
      have : ‖u₁ x‖ ≤ ‖v x‖ + ‖u₁ x - v x‖ := by
        simpa using norm_add_le (v x) (u₁ x - v x)
      nlinarith
    have hvx' : ‖v x‖ ≤ (1 + C₃) * ρ := by nlinarith
    have hΛx := abs_le_of_sClass ha hχ x
    rw [tAct_sq_sub]
    refine (norm_dotC_le _ _).trans ?_
    have h1 := norm_tAct_le hΛx (u₁ x - v x) (u₁ x)
    have h2 := norm_tAct_le hΛx (v x) (u₁ x - v x)
    have hsum : ‖tAct χ x (u₁ x - v x) (u₁ x) + tAct χ x (v x) (u₁ x - v x)‖ ≤
        18 * Λ * C₃ * (1 + C₃) * ρ ^ 4 := by
      refine (norm_add_le _ _).trans ?_
      have e1 : 9 * Λ * ‖u₁ x - v x‖ * ‖u₁ x‖ ≤ 9 * Λ * (C₃ * ρ ^ 3) * ((1 + C₃) * ρ) := by
        gcongr
      have e2 : 9 * Λ * ‖v x‖ * ‖u₁ x - v x‖ ≤ 9 * Λ * ((1 + C₃) * ρ) * (C₃ * ρ ^ 3) := by
        gcongr
      nlinarith
    calc 3 * ‖tAct χ x (u₁ x - v x) (u₁ x) + tAct χ x (v x) (u₁ x - v x)‖ * ‖v₀ x‖
        ≤ 3 * (18 * Λ * C₃ * (1 + C₃) * ρ ^ 4) * S₀ := by
          gcongr
          exact hv₀ x hx
      _ = 54 * Λ * C₃ * (1 + C₃) * ρ ^ 4 * S₀ := by ring
  refine (norm_setIntegral_le_of_norm_le_const volume_cubeQ_lt_top hpt).trans (le_of_eq ?_)
  ring

/-! ### Lemma P_S -/

/-- The bilinear test quantity `JS χ E E′ v₀ = ∫_Q χ(E,E′)·v₀`. -/
def JS (χ : Tens) (E E' v₀ : VF) : ℂ := ∫ x in cubeQ, dotC (tAct χ x (E x) (E' x)) (v₀ x)

/-- **Lemma P_S** (the form R5 consumes). Under `SSharpSize` with `r₁ ≤ 1`: with R0's data
hypothesis `SDataClose` at level `δ = ε⁴`, ω-data `E₁, E₂` of `C⁴` size `m` and a 2ω test datum
`v₀` of `C⁴` size `B`, `|JS χ − JS χ′| ≤ ε² E (1 + (2m)⁴) B`. -/
theorem lemmaPS {a M k r₁ C₃ : ℝ} (ha : 0 < a) (hr₁ : r₁ ≤ 1) (hC₃ : 0 ≤ C₃)
    (hS : SSharpSize a M k r₁ C₃) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ ρ₀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r₁ →
      ∀ χ χo χ' χo' : Tens, SClass a M χ → SClass a M χo → SClass a M χ' → SClass a M χo' →
      ∀ δ : ℝ, 0 < δ → SDataClose k ρ₀ r₀ δ χ χo χ' χo' →
      ∀ ε : ℝ, 0 < ε → ε ^ 4 = δ →
      ∀ E₁ E₂ v₀ : VF, IsMaxData k E₁ → IsMaxData k E₂ → IsMaxData (2 * k) v₀ →
      ∀ m B : ℝ, C4LeV E₁ m → C4LeV E₂ m → C4LeV v₀ B →
      2 * ε * m ≤ ρ₀ → 2 * ε * m ≤ r₁ →
      ‖JS χ E₁ E₂ v₀ - JS χ' E₁ E₂ v₀‖ ≤ ε ^ 2 * E * (1 + (2 * m) ^ 4) * B := by
  obtain ⟨E₂c, hE₂c, hES⟩ := lemmaES ha hr₁ hC₃ hS
  have hfA := faceA_nonneg
  refine ⟨√(12 * faceA) + 2 * E₂c, by positivity, ?_⟩
  intro ρ₀ r₀ hr₀ hr₀₁ χ χo χ' χo' hχ hχo hχ' hχo' δ hδ hD ε hε hεδ E₁ E₂ v₀ hE₁ hE₂ hv₀ m B
    hm₁ hm₂ hB h2 h2'
  have hm0 : 0 ≤ m := nonneg_of_c4LeV hm₁
  have hB0 : 0 ≤ B := nonneg_of_c4LeV hB
  have hv₀B : ∀ x ∈ cubeQc, ‖v₀ x‖ ≤ B := fun x hx => norm_le_of_c4LeV hB hx
  have hv₀Q : ∀ x ∈ cubeQ, ‖v₀ x‖ ≤ B := fun x hx => hv₀B x (cubeQ_subset_cubeQc hx)
  have hv₀c : ContinuousOn v₀ cubeQc := hv₀.1.continuous.continuousOn
  have hχc := continuous_of_sClass hχ
  have hχc' := continuous_of_sClass hχ'
  set ρ := 2 * ε * m with hρdef
  have hρ0 : 0 ≤ ρ := by positivity
  have hsq : √(tanSqV v₀) ≤ B * √(12 * faceA) := by
    calc √(tanSqV v₀) ≤ √(12 * (B ^ 2 * faceA)) := Real.sqrt_le_sqrt (tanSqV_le hv₀B)
      _ = B * √(12 * faceA) := by
          rw [show 12 * (B ^ 2 * faceA) = B ^ 2 * (12 * faceA) by ring,
            Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hB0]
  set T : Tens → VF → ℂ := fun p f => ∫ x in cubeQ, dotC (tAct p x (f x) (f x)) (v₀ x)
    with hTdef
  have hTsub : ∀ p p' : Tens, (∀ i j l, Continuous (p i j l)) →
      (∀ i j l, Continuous (p' i j l)) → ∀ f f' : VF,
      ContinuousOn f cubeQc → ContinuousOn f' cubeQc →
      ∫ x in cubeQ, dotC (tAct p x (f x) (f x) - tAct p' x (f' x) (f' x)) (v₀ x) =
        T p f - T p' f' := by
    intro p p' hp hp' f f' hf hf'
    simp only [hTdef, dotC_sub_left]
    exact integral_sub (integrableOn_tAct_dot hp hf hf hv₀c)
      (integrableOn_tAct_dot hp' hf' hf' hv₀c)
  -- one polarization datum
  have hone : ∀ W : VF, IsMaxData k W → C4LeV W ρ →
      ‖T χ W - T χ' W‖ ≤ δ * √(tanSqV v₀) + 2 * (E₂c * ρ ^ 4 * B) := by
    intro W hW hWc
    obtain ⟨u₁, u₂, u₁', u₂', hu, hu', hδ2⟩ := hD W hW (c4LeV_mono hWc h2)
    have hWo : ContinuousOn W cubeQc := hW.1.continuous.continuousOn
    have huo : ContinuousOn u₁ cubeQc := hu.1.continuousOn
    have huo' : ContinuousOn u₁' cubeQc := hu'.1.continuousOn
    have hA : ‖T χ u₁ - T χ' u₁'‖ ≤ δ * √(tanSqV v₀) := by
      rw [← hTsub χ χ' hχc hχc' u₁ u₁' huo huo']
      refine (norm_greenS_data_le_of_maxData hu hu' hv₀).trans ?_
      gcongr
      calc √(tanCurlSq fun x => u₂ x - u₂' x) ≤ √(δ ^ 2) := Real.sqrt_le_sqrt hδ2
        _ = δ := Real.sqrt_sq hδ.le
    have hBq : ‖T χ u₁ - T χ W‖ ≤ E₂c * ρ ^ 4 * B := by
      rw [← hTsub χ χ hχc hχc u₁ W huo hWo]
      exact hES ρ r₀ hρ0 hr₀.le h2' hr₀₁ χ χo hχ hχo W hW hWc u₁ u₂ hu v₀ B hv₀Q
    have hBq' : ‖T χ' u₁' - T χ' W‖ ≤ E₂c * ρ ^ 4 * B := by
      rw [← hTsub χ' χ' hχc' hχc' u₁' W huo' hWo]
      exact hES ρ r₀ hρ0 hr₀.le h2' hr₀₁ χ' χo' hχ' hχo' W hW hWc u₁' u₂' hu' v₀ B hv₀Q
    have hkey : T χ W - T χ' W = (T χ u₁ - T χ' u₁') - (T χ u₁ - T χ W) + (T χ' u₁' - T χ' W) := by
      ring
    rw [hkey]
    have h1 := norm_add_le (T χ u₁ - T χ' u₁' - (T χ u₁ - T χ W)) (T χ' u₁' - T χ' W)
    have h2 := norm_sub_le (T χ u₁ - T χ' u₁') (T χ u₁ - T χ W)
    linarith
  -- the two data `ε(E₁ ± E₂)`
  have hE₁4 := hE₁.1
  have hE₂4 := hE₂.1
  set Wp : VF := (ε : ℂ) • (E₁ + E₂) with hWp
  set Wm : VF := (ε : ℂ) • (E₁ + (-1 : ℂ) • E₂) with hWm
  have hWpM : IsMaxData k Wp := isMaxData_smul _ (isMaxData_add hE₁ hE₂)
  have hWmM : IsMaxData k Wm := isMaxData_smul _ (isMaxData_add hE₁ (isMaxData_smul _ hE₂))
  have hnε : ‖(ε : ℂ)‖ = ε := by rw [Complex.norm_real, Real.norm_of_nonneg hε.le]
  have hWpC : C4LeV Wp ρ := by
    have := c4LeV_smul (hE₁4.add hE₂4) (ε : ℂ) (c4LeV_add hE₁4 hE₂4 hm₁ hm₂)
    rw [hnε] at this
    exact c4LeV_mono this (le_of_eq (by rw [hρdef]; ring))
  have hWmC : C4LeV Wm ρ := by
    have h3 := c4LeV_smul hE₂4 (-1 : ℂ) hm₂
    have := c4LeV_smul (hE₁4.add (contDiff_const.smul hE₂4)) (ε : ℂ)
      (c4LeV_add hE₁4 (contDiff_const.smul hE₂4) hm₁ h3)
    rw [hnε] at this
    exact c4LeV_mono this (le_of_eq (by rw [hρdef]; simp; ring))
  have hp := hone Wp hWpM hWpC
  have hmn := hone Wm hWmM hWmC
  -- `T p Wp − T p Wm = 4 ε² JS p`
  have hpol : ∀ p : Tens, SClass a M p →
      T p Wp - T p Wm = (4 * (ε : ℂ) ^ 2) * JS p E₁ E₂ v₀ := by
    intro p hpc
    have hpc' := continuous_of_sClass hpc
    have hWpo : ContinuousOn Wp cubeQc := hWpM.1.continuous.continuousOn
    have hWmo : ContinuousOn Wm cubeQc := hWmM.1.continuous.continuousOn
    rw [← hTsub p p hpc' hpc' Wp Wm hWpo hWmo, JS, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have eWp : Wp x = (ε : ℂ) • (E₁ x + E₂ x) := rfl
    have eWm : Wm x = (ε : ℂ) • (E₁ x - E₂ x) := by
      simp only [hWm, Pi.smul_apply, Pi.sub_apply, neg_one_smul, ← sub_eq_add_neg]
    simp only
    rw [eWp, eWm, tAct_smul, tAct_smul, ← smul_sub, tAct_polar (fun i j l => hpc.2 i j l x),
      smul_smul, dotC_smul_left]
    ring
  have hJ : (4 * ε ^ 2) * ‖JS χ E₁ E₂ v₀ - JS χ' E₁ E₂ v₀‖ ≤
      2 * (δ * √(tanSqV v₀) + 2 * (E₂c * ρ ^ 4 * B)) := by
    have e : (4 * (ε : ℂ) ^ 2) * (JS χ E₁ E₂ v₀ - JS χ' E₁ E₂ v₀) =
        (T χ Wp - T χ' Wp) - (T χ Wm - T χ' Wm) := by
      rw [mul_sub, ← hpol χ hχ, ← hpol χ' hχ']; ring
    have hn := congrArg norm e
    rw [norm_mul, norm_mul, norm_pow, hnε] at hn
    have h4 : ‖(4 : ℂ)‖ = 4 := by simp
    rw [h4] at hn
    rw [hn]
    have := norm_sub_le (T χ Wp - T χ' Wp) (T χ Wm - T χ' Wm)
    linarith
  rw [← hεδ] at hJ
  have hρ4 : ρ ^ 4 = ε ^ 4 * (2 * m) ^ 4 := by rw [hρdef]; ring
  rw [hρ4] at hJ
  have hε2 : 0 < 4 * ε ^ 2 := by positivity
  have hX : 0 ≤ (2 * m) ^ 4 := by positivity
  have hS0 : 0 ≤ √(12 * faceA) := Real.sqrt_nonneg _
  have hgoal : (4 * ε ^ 2) * ‖JS χ E₁ E₂ v₀ - JS χ' E₁ E₂ v₀‖ ≤
      (4 * ε ^ 2) * (ε ^ 2 * (√(12 * faceA) + 2 * E₂c) * (1 + (2 * m) ^ 4) * B) := by
    refine hJ.trans ?_
    have h1 : ε ^ 4 * √(tanSqV v₀) ≤ ε ^ 4 * (B * √(12 * faceA)) := by gcongr
    have e : (4 * ε ^ 2) * (ε ^ 2 * (√(12 * faceA) + 2 * E₂c) * (1 + (2 * m) ^ 4) * B) =
        2 * (ε ^ 4 * (B * √(12 * faceA)) + 2 * (E₂c * (ε ^ 4 * (2 * m) ^ 4) * B)) +
          ε ^ 4 * B * (2 * √(12 * faceA) + 4 * √(12 * faceA) * (2 * m) ^ 4 + 8 * E₂c +
            4 * E₂c * (2 * m) ^ 4) := by
      ring
    rw [e]
    have : 0 ≤ ε ^ 4 * B * (2 * √(12 * faceA) + 4 * √(12 * faceA) * (2 * m) ^ 4 + 8 * E₂c +
        4 * E₂c * (2 * m) ^ 4) := by
      positivity
    nlinarith
  exact le_of_mul_le_mul_left hgoal hε2

end MathlibExt.Analysis.Scattering.SHGMaxwellStability3D
