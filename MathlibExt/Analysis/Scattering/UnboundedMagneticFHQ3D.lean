/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticA24Good3D

/-!
# A2-4 piece (f): the `q`-part of `(0, −iA)` and the `τ(A − A^low)` term on good frames

`hq_holds : HQTheorem`, the statement frozen in `a2/d5c/f/F_HQ_FREEZE.lean` (sha 5f5dcee6), from
`habSrcQ_good` (data `gradDatum P`, `t := s`, `η = T^{-c_q/2}`) and `habSrcHigh_good`
(`t := s`, `η = T^{-1-c_h/2}`, `K = 0`), with `X(θw) ≤ C_θ X(w)` (`habX_schwartzMul_le`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal ComplexConjugate SchwartzMap FourierTransform
open MathlibExt.Analysis.Scattering
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSrcSplit3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticExpand3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieces3D (ampNorm dataNorm)

local notation "E3" => EuclideanSpace ℝ (Fin 3)

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticFHQ3D

/-- **(f)** On the block `[T, 2T]`, off one measurable bad set of product mass `≤ T · C T^{-c}`
(chosen before the amplitudes), for every amplitude `a` and every Lemma aq amplitude `b = a` on
`ball 0 (9/10)`: `‖srcQ (0, −iA) a (θw)‖ + ‖∫ τ(A − A^low) b θw‖ ≤ C ampNorm τ b X(w)^{1/2}` on the
frame `rotHabFrame U`. Uniform in the potential (`Σ‖Aⱼ‖_{s,3} ≤ ε₀`, `A = 0` off radius `4/5`). -/
def HQStmt (s ε₀ : ℝ) (θ ψ : 𝓢(E3, ℂ)) : Prop :=
  ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∃ c : ℝ, 0 < c ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧
    ∀ P : MagPot, UnboundedMagneticBilin3D.MagIntCoeff P → (∀ j, Measurable (P.A j)) →
      (∀ j (x : E3), 4 / 5 < ‖x‖ → P.A j x = 0) →
      ∑ j, slobNorm s (fun x => (P.A j x : ℂ)) ≤ ENNReal.ofReal ε₀ →
      ∀ T : ℝ, T₀ ≤ T →
      ∃ Bad : Set (ℝ × Rot), MeasurableSet Bad ∧
        ((volume.restrict (Icc T (2 * T))).prod rotRho) Bad ≤
          ENNReal.ofReal T * (C * ENNReal.ofReal (T ^ (-c))) ∧
        ∀ τ ∈ Icc T (2 * T), ∀ U : Rot, (τ, U) ∉ Bad → ∀ a b : 𝓢(E3, ℂ),
          HabermanAvgAqGood3D.HabAqAmp 1 (⇑b) → (∀ x ∈ ball (0 : E3) (9 / 10), a x = b x) →
          ∀ w : 𝓢(E3, ℂ),
            ‖srcQ (UnboundedMagneticSrcSplit3D.gradDatum P) a
                (HabermanLocalizedSmall3D.schwartzMul θ w)‖ₑ +
              ‖∫ x, srcHighI τ (rotHabFrame U) P (habAlow ψ T P) b
                (HabermanLocalizedSmall3D.schwartzMul θ w) x‖ₑ ≤
              C * ampNorm τ b * habX τ (rotHabFrame U) (1 / 2) w ^ (1 / 2 : ℝ)

/-- **The frozen theorem (f).** -/
def HQTheorem : Prop :=
  ∀ {s ε₀ : ℝ}, 1 / 3 < s → s < 1 → 0 ≤ ε₀ → ∀ {θ ψ : 𝓢(E3, ℂ)},
    (∀ x ∈ ball (0 : E3) (9 / 10), θ x = 1) → HasCompactSupport (ψ : E3 → ℂ) →
    tsupport (ψ : E3 → ℂ) ⊆ closedBall 0 1 → (∀ x, ‖ψ x‖ ≤ 1) → (∀ x, conj (ψ x) = ψ x) →
    (∀ x ∈ closedBall (0 : E3) (4 / 5), ψ x = 1) → HQStmt s ε₀ θ ψ

/-! ### Real exponent bookkeeping -/

theorem rpow_q_mass {T a c : ℝ} (hT : 1 ≤ T) (hc : c ≤ a / 2) :
    T ^ (-a) * (T ^ (-a / 2))⁻¹ ≤ T ^ (-c) := by
  have hT0 : 0 < T := by linarith
  rw [← Real.rpow_neg hT0.le, ← Real.rpow_add hT0]
  exact Real.rpow_le_rpow_of_exponent_le hT (by linarith)

theorem rpow_h_mass {T a c : ℝ} (hT : 1 ≤ T) (hc : c ≤ a / 2) :
    T ^ (-a) * (100 * T)⁻¹ * (T ^ (-1 - a / 2))⁻¹ ≤ T ^ (-c) := by
  have hT0 : 0 < T := by linarith
  have e : T ^ (-a) * (100 * T)⁻¹ * (T ^ (-1 - a / 2))⁻¹ = T ^ (-a / 2) / 100 := by
    rw [← Real.rpow_neg hT0.le, mul_inv, mul_comm (100 : ℝ)⁻¹, ← mul_assoc,
      mul_right_comm, ← Real.rpow_neg_one T, ← Real.rpow_add hT0, ← Real.rpow_add hT0]
    rw [show -a + -1 + -(-1 - a / 2) = -a / 2 by ring]; ring
  rw [e]
  have h1 : T ^ (-a / 2) ≤ T ^ (-c) := Real.rpow_le_rpow_of_exponent_le hT (by linarith)
  have h2 : 0 ≤ T ^ (-a / 2) := by positivity
  linarith

theorem four_tau_le {T τ a : ℝ} (hT : 1 ≤ T) (hτ : τ ∈ Icc T (2 * T)) (ha : 0 < a) :
    4 * τ * τ ^ (-a) * (100 * T)⁻¹ ≤ 8 / 100 := by
  have hT0 : 0 < T := by linarith
  have hτ0 : 0 < τ := by linarith [hτ.1]
  have h1 : τ ^ (-a) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hτ.1]) (by linarith)
  have h2 : 0 ≤ τ ^ (-a) := by positivity
  have h3 : τ * τ ^ (-a) ≤ 2 * T := by nlinarith [hτ.2]
  calc 4 * τ * τ ^ (-a) * (100 * T)⁻¹ = 4 * (τ * τ ^ (-a)) / (100 * T) := by ring
    _ ≤ 4 * (2 * T) / (100 * T) := by gcongr
    _ = 8 / 100 := by rw [div_eq_div_iff (by positivity) (by norm_num)]; ring

theorem four_tau_eta_le {T τ a : ℝ} (hT : 1 ≤ T) (hτ : τ ∈ Icc T (2 * T)) (ha : 0 < a) :
    4 * τ * T ^ (-1 - a / 2) ≤ 8 := by
  have hT0 : 0 < T := by linarith
  have e : T ^ (-1 - a / 2) = T⁻¹ * T ^ (-a / 2) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hT0]; ring_nf
  have h1 : T ^ (-a / 2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hT (by linarith)
  have h2 : 0 ≤ T ^ (-a / 2) := by positivity
  rw [e]
  have : τ * T⁻¹ ≤ 2 := by rw [← div_eq_mul_inv, div_le_iff₀ hT0]; linarith [hτ.2]
  have h3 : 0 ≤ τ * T⁻¹ := mul_nonneg (by linarith [hτ.1]) (inv_nonneg.2 hT0.le)
  calc 4 * τ * (T⁻¹ * T ^ (-a / 2)) = 4 * (τ * T⁻¹) * T ^ (-a / 2) := by ring
    _ ≤ 4 * 2 * 1 := by gcongr
    _ = 8 := by norm_num

theorem tail_le_one {T τ s : ℝ} {K : ℕ} (hT : 1 ≤ T) (hτ : τ ∈ Icc T (2 * T)) (hs : 0 < s)
    (hK : (8 * T) ^ s⁻¹ < (2 : ℝ) ^ K) :
    ENNReal.ofReal (4 * τ) * ENNReal.ofReal (((2 : ℝ) ^ K * (100 * T)) ^ (-s)) *
      (ENNReal.ofReal τ)⁻¹ ^ (1 / 2 : ℝ) ≤ 1 := by
  have hT0 : 0 < T := by linarith
  have hτ1 : 1 ≤ τ := hT.trans hτ.1
  have h2K : (0 : ℝ) < 2 ^ K := by positivity
  have hpow : 8 * T ≤ ((2 : ℝ) ^ K) ^ s := by
    have := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) hK.le hs.le
    rwa [Real.rpow_inv_rpow (by linarith) hs.ne'] at this
  have hpos : 0 < ((2 : ℝ) ^ K) ^ s := Real.rpow_pos_of_pos h2K s
  have hy : ((2 : ℝ) ^ K * (100 * T)) ^ (-s) ≤ (((2 : ℝ) ^ K) ^ s)⁻¹ := by
    rw [← Real.rpow_neg h2K.le]
    exact Real.rpow_le_rpow_of_nonpos h2K (le_mul_of_one_le_right h2K.le (by linarith))
      (by linarith)
  have h0 : 0 ≤ ((2 : ℝ) ^ K * (100 * T)) ^ (-s) :=
    Real.rpow_nonneg (mul_nonneg h2K.le (by linarith)) _
  have h1 : 4 * τ * ((2 : ℝ) ^ K * (100 * T)) ^ (-s) ≤ 1 := by
    calc 4 * τ * ((2 : ℝ) ^ K * (100 * T)) ^ (-s) ≤ (8 * T) * (((2 : ℝ) ^ K) ^ s)⁻¹ :=
          mul_le_mul (by linarith [hτ.2]) hy h0 (by linarith)
      _ ≤ ((2 : ℝ) ^ K) ^ s * (((2 : ℝ) ^ K) ^ s)⁻¹ :=
          mul_le_mul_of_nonneg_right hpow (inv_nonneg.2 hpos.le)
      _ = 1 := mul_inv_cancel₀ hpos.ne'
  have h2 : (ENNReal.ofReal τ)⁻¹ ^ (1 / 2 : ℝ) ≤ 1 := by
    refine ENNReal.rpow_le_one ?_ (by norm_num)
    exact ENNReal.inv_le_one.2 (by simpa using ENNReal.ofReal_le_ofReal hτ1)
  rw [← ENNReal.ofReal_mul (by linarith)]
  calc _ ≤ 1 * 1 := mul_le_mul' ((ENNReal.ofReal_le_ofReal h1).trans_eq ENNReal.ofReal_one) h2
    _ = 1 := one_mul 1

/-! ### The data `(0, −iA)` -/

open UnboundedMagneticSrcSplit3D in
theorem dataNorm_gradDatum (s : ℝ) (P : MagPot) :
    dataNorm s (gradDatum P).g0 (gradDatum P).g = ∑ j, slobNorm s (fun x => (P.A j x : ℂ)) := by
  have h0 : slobNorm s (gradDatum P).g0 = 0 := by
    change slobNorm s (fun _ => (0 : ℂ)) = 0; simp [slobNorm]
  have hj : ∀ j, slobNorm s ((gradDatum P).g j) = slobNorm s (fun x => (P.A j x : ℂ)) := by
    intro j
    change slobNorm s (fun x => -(Complex.I * (P.A j x : ℂ))) = _
    have h := UnboundedMagneticSrcSplit3D.slobNorm_const_mul s (-Complex.I) (fun x => (P.A j x : ℂ))
    have hI : ‖(-Complex.I : ℂ)‖ₑ = 1 := by
      rw [eNorm_neg, eNorm_eq_nnNorm, Complex.nnNorm_I]; rfl
    rw [hI, one_mul] at h
    simpa only [neg_mul] using h
  simp only [dataNorm, h0, hj, zero_add]

open UnboundedMagneticSrcSplit3D in
theorem habAqData_gradDatum {P : MagPot} (hP : UnboundedMagneticBilin3D.MagIntCoeff P)
    (hAm : ∀ j, Measurable (P.A j)) (hv : ∀ j (x : E3), 4 / 5 < ‖x‖ → P.A j x = 0) :
    HabermanAvgAqGood3D.HabAqData 1 (gradDatum P).g0 (gradDatum P).g := by
  refine ⟨integrable_zero _ _ _, measurable_const, by simp [gradDatum], fun i => ⟨?_, ?_, ?_⟩⟩
  · exact ((hP.A i).const_mul Complex.I).neg
  · exact ((Complex.measurable_ofReal.comp (hAm i)).const_mul Complex.I).neg
  · intro x hx
    by_contra h
    rw [mem_closedBall, dist_zero_right, not_le] at h
    exact hx (by simp [gradDatum, hv i x (by linarith)])

/-! ### The theorem -/

open MathlibExt.Analysis.Scattering.UnboundedMagneticSrcSplit3D
  MathlibExt.Analysis.Scattering.UnboundedMagneticSrcQGood3D
  MathlibExt.Analysis.Scattering.UnboundedMagneticGoodSet3D
  MathlibExt.Analysis.Scattering.UnboundedMagneticA24Dual3D
  MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D
  MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieces3D in
/-- **(f)**, proved. -/
theorem hq_holds : HQTheorem := by
  intro s ε₀ hs13 hs1 hε θ ψ hθ hψc hψ1 hψb hψr hψ45
  have hs0 : 0 < s := by linarith
  obtain ⟨Cq, hCq, cq, hcq, Tq, hTq, hQ⟩ := habSrcQ_good hs0 hs1.le
  obtain ⟨Ch, hCh, ch, hch, Th, hTh, hH⟩ :=
    habSrcHigh_good hψc hψ1 hψb hψr hs0 hs1 (s := s) (by linarith) hs1.le
  obtain ⟨Cθ, hCθ0, hCθ⟩ := habX_schwartzMul_le θ
  set kW : ℝ≥0∞ := HabermanDyadicSlob3D.kerW s (𝓕⁻ (HabermanDyadicSlob3D.lpBump : E3 → ℂ)) ^
    (2 / 3 : ℝ) with hkW
  have hkWt : kW ≠ ⊤ := by
    have : HabermanDyadicSlob3D.kerW s (𝓕⁻ (HabermanDyadicSlob3D.lpBump : E3 → ℂ)) < ⊤ := by
      rw [← SchwartzMap.fourierInv_coe]; exact HabermanDyadicSlob3D.kerW_lt_top (by linarith) hs1.le _
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) this.ne
  set V6 : ℝ≥0∞ := volume (closedBall (0 : E3) 1) ^ (1 / 6 : ℝ) with hV6
  have hV6t : V6 ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) measure_closedBall_lt_top.ne
  set Cθ' : ℝ≥0∞ := ENNReal.ofReal Cθ ^ (1 / 2 : ℝ) with hCθ'
  have hCθ't : Cθ' ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  set E : ℝ≥0∞ := ENNReal.ofReal ε₀ with hE
  set Kq : ℝ≥0∞ := Cq * E + 1 with hKq
  set Kh : ℝ≥0∞ := Cθ' * (Ch * ENNReal.ofReal (8 / 100) * E + 3 * ENNReal.ofReal 8 +
    3 * (kW * E * V6)) with hKh
  set C : ℝ≥0∞ := (Cq + Ch) * E + (Kq + Kh) with hC
  have hCt : C ≠ ⊤ := by
    have hEt : E ≠ ⊤ := ENNReal.ofReal_ne_top
    simp only [C, Kq, Kh]
    repeat' first
      | exact ENNReal.add_ne_top.2 ⟨by assumption, by assumption⟩
      | apply ENNReal.add_ne_top.2; refine ⟨?_, ?_⟩
      | apply ENNReal.mul_ne_top
      | exact ENNReal.ofReal_ne_top
      | exact ENNReal.one_ne_top
      | exact ENNReal.ofNat_ne_top
      | assumption
  set c : ℝ := min cq ch / 2 with hc
  have hc0 : 0 < c := by positivity
  have hcq : c ≤ cq / 2 := by have := min_le_left cq ch; simp only [c]; linarith
  have hchc : c ≤ ch / 2 := by have := min_le_right cq ch; simp only [c]; linarith
  refine ⟨C, hCt, c, hc0, max Tq Th, hTq.trans (le_max_left _ _), ?_⟩
  intro P hP hAm hv hsl T hT
  have hT1 : 1 ≤ T := hTq.trans ((le_max_left _ _).trans hT)
  have hT0 : 0 < T := by linarith
  -- the q-part
  have hηq : ENNReal.ofReal (T ^ (-cq / 2)) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  obtain ⟨BQ, hBQm, hBQμ, hBQ⟩ := hQ stdHabFrame (magIntCoeff_gradDatum hP) le_rfl
    (habAqData_gradDatum hP hAm hv) (r := 4 / 5) (R := 9 / 10) (by norm_num)
    (fun _ _ => rfl) (fun j x hx => by simp [gradDatum, hv j x hx]) hθ
    ((le_max_left Tq Th).trans hT) hηq
  -- the high part
  have hηh : ENNReal.ofReal (T ^ (-1 - ch / 2)) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  have hψA : ∀ j x, (P.A j x : ℂ) = ψ x * P.A j x := by
    intro j x
    by_cases hx : ‖x‖ ≤ 4 / 5
    · rw [hψ45 x (by simpa using hx), one_mul]
    · rw [hv j x (lt_of_not_ge hx)]; simp
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt ((8 * T) ^ s⁻¹) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨BH, hBHm, hBHμ, hBH⟩ := hH stdHabFrame P hP.A
    (fun j => Complex.measurable_ofReal.comp (hAm j)) hψA ((le_max_right Tq Th).trans hT) hηh K
  have hD : dataNorm s (gradDatum P).g0 (gradDatum P).g ≤ E := by
    rw [dataNorm_gradDatum]; exact hsl
  have hslj : ∀ j, slobNorm s (fun x => (P.A j x : ℂ)) ≤ E := fun j =>
    (Finset.single_le_sum (f := fun j => slobNorm s (fun x => (P.A j x : ℂ)))
      (fun _ _ => zero_le) (Finset.mem_univ j)).trans hsl
  refine ⟨BQ ∪ BH, hBQm.union hBHm, ?_, ?_⟩
  · -- the mass
    have mq : ENNReal.ofReal T * (Cq * ENNReal.ofReal (T ^ (-cq)) *
        dataNorm s (gradDatum P).g0 (gradDatum P).g) / ENNReal.ofReal (T ^ (-cq / 2)) ≤
        ENNReal.ofReal T * (Cq * E * ENNReal.ofReal (T ^ (-c))) := by
      rw [div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos (by positivity)]
      calc _ = ENNReal.ofReal T * (Cq * dataNorm s (gradDatum P).g0 (gradDatum P).g *
            (ENNReal.ofReal (T ^ (-cq)) * ENNReal.ofReal ((T ^ (-cq / 2))⁻¹))) := by ring
        _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          gcongr
          exact rpow_q_mass hT1 hcq
    have mh : ∀ j : Fin 3, ENNReal.ofReal T * (Ch * ENNReal.ofReal (T ^ (-ch)) *
        (ENNReal.ofReal (100 * T)⁻¹ * slobNorm s (fun x => (P.A j x : ℂ)))) /
          ENNReal.ofReal (T ^ (-1 - ch / 2)) ≤
        ENNReal.ofReal T * Ch * ENNReal.ofReal (T ^ (-c)) * slobNorm s (fun x => (P.A j x : ℂ)) := by
      intro j
      rw [div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos (by positivity)]
      calc _ = ENNReal.ofReal T * Ch * (ENNReal.ofReal (T ^ (-ch)) * ENNReal.ofReal (100 * T)⁻¹ *
            ENNReal.ofReal ((T ^ (-1 - ch / 2))⁻¹)) * slobNorm s (fun x => (P.A j x : ℂ)) := by ring
        _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          gcongr
          exact rpow_h_mass hT1 hchc
    refine (measure_union_le _ _).trans ((add_le_add (hBQμ.trans mq)
      (hBHμ.trans (Finset.sum_le_sum fun j _ => mh j))).trans ?_)
    rw [← Finset.mul_sum]
    calc ENNReal.ofReal T * (Cq * E * ENNReal.ofReal (T ^ (-c))) +
          ENNReal.ofReal T * Ch * ENNReal.ofReal (T ^ (-c)) *
            ∑ j, slobNorm s (fun x => (P.A j x : ℂ)) ≤
        ENNReal.ofReal T * (Cq * E * ENNReal.ofReal (T ^ (-c))) +
          ENNReal.ofReal T * Ch * ENNReal.ofReal (T ^ (-c)) * E := by gcongr
      _ = ENNReal.ofReal T * ((Cq + Ch) * E * ENNReal.ofReal (T ^ (-c))) := by ring
      _ ≤ _ := by gcongr; exact le_self_add
  · -- the good frames
    intro τ hτ U hU a b hb hab w
    have hτ1 : 1 ≤ τ := hT1.trans hτ.1
    have q := hBQ τ hτ U (fun h => hU (Or.inl h)) a b hb hab w
    have h := hBH τ hτ U (fun h => hU (Or.inr h)) b hb (HabermanLocalizedSmall3D.schwartzMul θ w)
    rw [← rotHabFrame_eq_map] at q h
    set X := habX τ (rotHabFrame U) (1 / 2) w ^ (1 / 2 : ℝ) with hX
    set Xθ := habX τ (rotHabFrame U) (1 / 2) (HabermanLocalizedSmall3D.schwartzMul θ w) with hXθdef
    have hXθ : Xθ ^ (1 / 2 : ℝ) ≤ Cθ' * X := by
      rw [hCθ', hX, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
      exact ENNReal.rpow_le_rpow (hCθ τ hτ1 _ w) (by norm_num)
    set amp := ampNorm τ (⇑b) with hamp
    -- q-part
    have hq : ‖srcQ (gradDatum P) a (HabermanLocalizedSmall3D.schwartzMul θ w)‖ₑ ≤
        Kq * amp * X := by
      refine q.trans (mul_le_mul' (mul_le_mul' (add_le_add ?_ ?_) le_rfl) le_rfl)
      · calc Cq * ENNReal.ofReal (τ ^ (-cq)) * dataNorm s (gradDatum P).g0 (gradDatum P).g
            ≤ Cq * 1 * E := by
              gcongr
              exact ENNReal.ofReal_le_one.2
                (Real.rpow_le_one_of_one_le_of_nonpos hτ1 (by linarith))
          _ = Cq * E := by rw [mul_one]
      · exact ENNReal.ofReal_le_one.2 (Real.rpow_le_one_of_one_le_of_nonpos hT1 (by linarith))
    -- high part, termwise
    set G := Cθ' * amp * X with hG
    have hterm : ∀ j : Fin 3,
        ENNReal.ofReal (4 * τ) * ((Ch * ENNReal.ofReal (τ ^ (-ch)) *
            (ENNReal.ofReal (100 * T)⁻¹ * slobNorm s (fun x => (P.A j x : ℂ))) +
              ENNReal.ofReal (T ^ (-1 - ch / 2))) * amp * Xθ ^ (1 / 2 : ℝ) +
          kW * ENNReal.ofReal (((2 : ℝ) ^ K * (100 * T)) ^ (-s)) *
            slobD s (fun x => (P.A j x : ℂ)) ^ (1 / 3 : ℝ) *
              eLpNorm (⇑b) 6 volume * ((ENNReal.ofReal τ)⁻¹ * Xθ) ^ (1 / 2 : ℝ)) ≤
        Ch * ENNReal.ofReal (8 / 100) * slobNorm s (fun x => (P.A j x : ℂ)) * G +
          (ENNReal.ofReal 8 + kW * E * V6) * G := by
      intro j
      have t1 : ENNReal.ofReal (4 * τ) * ((Ch * ENNReal.ofReal (τ ^ (-ch)) *
            (ENNReal.ofReal (100 * T)⁻¹ * slobNorm s (fun x => (P.A j x : ℂ))) +
              ENNReal.ofReal (T ^ (-1 - ch / 2))) * amp * Xθ ^ (1 / 2 : ℝ)) ≤
          (Ch * slobNorm s (fun x => (P.A j x : ℂ)) * ENNReal.ofReal (8 / 100) +
            ENNReal.ofReal 8) * amp * (Cθ' * X) := by
        calc _ = (Ch * slobNorm s (fun x => (P.A j x : ℂ)) * (ENNReal.ofReal (4 * τ) *
              ENNReal.ofReal (τ ^ (-ch)) * ENNReal.ofReal (100 * T)⁻¹) +
                ENNReal.ofReal (4 * τ) * ENNReal.ofReal (T ^ (-1 - ch / 2))) * amp *
                  Xθ ^ (1 / 2 : ℝ) := by ring
          _ ≤ _ := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            gcongr
            · exact four_tau_le hT1 hτ hch
            · exact four_tau_eta_le hT1 hτ hch
      have t2 : ENNReal.ofReal (4 * τ) * (kW * ENNReal.ofReal (((2 : ℝ) ^ K * (100 * T)) ^ (-s)) *
            slobD s (fun x => (P.A j x : ℂ)) ^ (1 / 3 : ℝ) *
              eLpNorm (⇑b) 6 volume * ((ENNReal.ofReal τ)⁻¹ * Xθ) ^ (1 / 2 : ℝ)) ≤
          kW * E * (V6 * amp) * 1 * (Cθ' * X) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        calc _ = kW * slobD s (fun x => (P.A j x : ℂ)) ^ (1 / 3 : ℝ) *
              eLpNorm (⇑b) 6 volume * (ENNReal.ofReal (4 * τ) *
                ENNReal.ofReal (((2 : ℝ) ^ K * (100 * T)) ^ (-s)) *
                (ENNReal.ofReal τ)⁻¹ ^ (1 / 2 : ℝ)) * Xθ ^ (1 / 2 : ℝ) := by ring
          _ ≤ _ := by
            gcongr
            · exact (UnboundedMagneticAqPieces3D.slobD_rpow_le_slobNorm s _).trans (hslj j)
            · exact (eLpNorm_six_le_top b.continuous.aestronglyMeasurable hb.2.2.2.2.1 le_rfl).trans
                (mul_le_mul' le_rfl (eLpNorm_top_le_ampNorm τ b))
            · exact tail_le_one hT1 hτ hs0 hK
      rw [mul_add]
      refine (add_le_add t1 t2).trans_eq ?_
      simp only [G]; ring
    have hhigh := h.trans (Finset.sum_le_sum fun j _ => hterm j)
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hhigh
    have hh2 : ‖∫ x, srcHighI τ (rotHabFrame U) P (habAlow ψ T P) b
        (HabermanLocalizedSmall3D.schwartzMul θ w) x‖ₑ ≤ Kh * amp * X := by
      refine hhigh.trans ?_
      calc Ch * ENNReal.ofReal (8 / 100) * (∑ j, slobNorm s (fun x => (P.A j x : ℂ))) * G +
            ((3 : ℕ) : ℝ≥0∞) * ((ENNReal.ofReal 8 + kW * E * V6) * G) ≤
          Ch * ENNReal.ofReal (8 / 100) * E * G +
            ((3 : ℕ) : ℝ≥0∞) * ((ENNReal.ofReal 8 + kW * E * V6) * G) := by gcongr
        _ = Kh * amp * X := by simp only [G, Kh]; push_cast; ring
    calc _ ≤ Kq * amp * X + Kh * amp * X := add_le_add hq hh2
      _ = (Kq + Kh) * amp * X := by ring
      _ ≤ C * amp * X := by gcongr; exact le_add_self

end MathlibExt.Analysis.Scattering.UnboundedMagneticFHQ3D
