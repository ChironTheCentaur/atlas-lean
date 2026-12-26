/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SHGDesign3D
public import MathlibExt.Analysis.Scattering.SHGMaxwellContract3D
public import MathlibExt.Analysis.Scattering.KerrMaxwellAssembly3D

/-!
# Theorem S: log stability of the full second-harmonic tensor (rung R5, assembly)

Plan: `diffraction-tomography/shg/LEAN_PLAN.md`, rung R5; `PAPER_STEP.md` §6.

`shgStabThmS : SHGStabThmS` proves the frozen statement of rung R0 with `C = √(27(1+36M²))(16π)⁴`.
For a lattice frequency `|k| < T`, Lemma S₂ (`lemmaS2`, every `k` with `8k²` odd, every `ξ`) gives
32 plane-wave triples whose data functionals bound every entry of `(χ − χ′)^(k)`; Lemma P_S
(`lemmaPS`, with `SSharpSize` from R1+R2, `exists_sSharpSize_uncond`) bounds the data functionals
by `ε²E(1+(2m)⁴)B` at `ε⁴ = δ`. The Parseval split (`parseval_split8`, Kerr R5) with the class bound
`Σᵢⱼ‖Δ∂ᵢ∂ⱼ(χ − χ′)_{ijl}‖² ≤ 36M²` handles `|k| ≥ T`. With `ε = e^{−4πT}` and
`T = log(1/δ)/(16π)` every entry is `≤ (1+36M²)^{1/2} T⁻⁴` in `L²`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Real Filter Topology

namespace MathlibExt.Analysis.Scattering.SHGTheoremS3D

open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.QuadGradForward3D
open MathlibExt.Analysis.Scattering.KerrMaxwellStability3D
open MathlibExt.Analysis.Scattering.SHGMaxwellStability3D
open MathlibExt.Analysis.Scattering.SHGDesign3D
open MathlibExt.Analysis.Scattering.SHGForward3D

/-! ### Sizes of the plane waves -/

lemma norm_le_of_nsq_le {p : Fin 3 → ℂ} {c : ℝ} (hc : 0 ≤ c) (hp : nsq p ≤ c ^ 2) : ‖p‖ ≤ c := by
  refine (pi_norm_le_iff_of_nonneg hc).2 fun i => ?_
  have h : ‖p i‖ ^ 2 ≤ nsq p :=
    Finset.single_le_sum (f := fun j => ‖p j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  nlinarith [norm_nonneg (p i)]

/-- Size of a plane wave with `‖p‖ ≤ c` and `|ζ|² ≤ 2t² + k²`. -/
lemma c4LeV_pw {ζ p : Fin 3 → ℂ} {t k c : ℝ} (ht : 0 ≤ t) (hk : 0 ≤ k) (hp : ‖p‖ ≤ c)
    (hζ : nsq ζ ≤ 2 * t ^ 2 + k ^ 2) :
    C4LeV (planeWave ζ p) (c * Real.exp (π * (3 * (t + k))) * (1 + 3 * (t + k)) ^ 4) := by
  intro x hx n hn
  refine (c4LeV_planeWave ζ p x hx n hn).trans ?_
  have hz := zN_le_of_nsq ht hk hζ
  have hz0 := zN_nonneg ζ
  have hc : 0 ≤ c := (norm_nonneg p).trans hp
  unfold sizeK
  gcongr

/-! ### Linearity of the data functional -/

lemma continuous_tAct_dot {χ : Tens} (hχ : ∀ i j l, Continuous (χ i j l)) {E E' v : VF}
    (hE : Continuous E) (hE' : Continuous E') (hv : Continuous v) :
    Continuous fun x => dotC (tAct χ x (E x) (E' x)) (v x) := by
  simp only [dotC, tAct]
  refine continuous_finsetSum _ fun i _ => Continuous.mul ?_ ((continuous_apply i).comp hv)
  refine continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun l _ => ?_
  exact ((Complex.continuous_ofReal.comp (hχ i j l)).mul ((continuous_apply j).comp hE)).mul
    ((continuous_apply l).comp hE')

/-- The difference tensor. -/
def dT (χ χ' : Tens) : Tens := fun i j l x => χ i j l x - χ' i j l x

lemma JS_sub {χ χ' : Tens} (hχ : ∀ i j l, Continuous (χ i j l))
    (hχ' : ∀ i j l, Continuous (χ' i j l)) {E E' v : VF} (hE : Continuous E)
    (hE' : Continuous E') (hv : Continuous v) :
    JS (dT χ χ') E E' v = JS χ E E' v - JS χ' E E' v := by
  have hi : ∀ p : Tens, (∀ i j l, Continuous (p i j l)) →
      IntegrableOn (fun x => dotC (tAct p x (E x) (E' x)) (v x)) cubeQ := fun p hp =>
    KerrMaxwellStability3D.integrableOn_cubeQ (continuous_tAct_dot hp hE hE' hv).continuousOn
  unfold JS
  rw [← integral_sub (hi χ hχ) (hi χ' hχ')]
  congr 1
  funext x
  simp only [dotC, tAct, dT, Fin.sum_univ_three]
  push_cast
  ring

/-! ### One Fourier coefficient -/

/-- The `C⁴` size of the two ω waves at `|ξ| ≤ T`. -/
def mS (k T : ℝ) : ℝ := 3 * Real.exp (π * (3 * ((T / 2 + k) + k))) * (1 + 3 * ((T / 2 + k) + k)) ^ 4

/-- The `C⁴` size of the 2ω test wave. -/
def bS (k : ℝ) : ℝ := 2 * Real.exp (π * (3 * (0 + 2 * k))) * (1 + 3 * (0 + 2 * k)) ^ 4

lemma norm_cf_diff_le_S {a k T m W : ℝ} (ha : 0 < a) (hk : 0 < k) (hT : 0 ≤ T)
    {χ χ' : Tens} (hχ : ∀ i j l, Continuous (χ i j l)) (hχ' : ∀ i j l, Continuous (χ' i j l))
    (hsym : ∀ i j l x, χ i j l x = χ i l j x) (hsym' : ∀ i j l x, χ' i j l x = χ' i l j x)
    (hds : ∀ i j l, tsupport (fun x => χ i j l x - χ' i j l x) ⊆ cubeK a)
    (hm : mS k T ≤ m)
    (hI : ∀ E₁ E₂ v₀ : VF, IsMaxData k E₁ → IsMaxData k E₂ → IsMaxData (2 * k) v₀ →
      C4LeV E₁ m → C4LeV E₂ m → C4LeV v₀ (bS k) →
      ‖JS χ E₁ E₂ v₀ - JS χ' E₁ E₂ v₀‖ ≤ W)
    (kk : Z3) (hkk : kn kk < T) (i j l : Fin 3) :
    ‖cf (fun x => χ i j l x - χ' i j l x) kk‖ ≤ ((2 * π) ^ 3)⁻¹ * KS * W := by
  obtain ⟨Z, Z', H, P, P', Q, hW, hB⟩ := lemmaS2 hk (zR kk)
  have hk0 := hk.le
  have hr : QuadGradForward3D.eNorm (zR kk) ≤ T := by rw [eNorm_zR]; exact hkk.le
  have hr0 : 0 ≤ QuadGradForward3D.eNorm (zR kk) := Real.sqrt_nonneg _
  have ht0 : 0 ≤ T / 2 + k := by positivity
  have hsq : 2 * (QuadGradForward3D.eNorm (zR kk) / 2 + k) ^ 2 + k ^ 2 ≤
      2 * (T / 2 + k) ^ 2 + k ^ 2 := by
    have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ QuadGradForward3D.eNorm (zR kk) / 2 + k)
      (by linarith : QuadGradForward3D.eNorm (zR kk) / 2 + k ≤ T / 2 + k) 2
    linarith
  have hdc : ∀ i j l, Continuous (dT χ χ' i j l) := fun i j l => (hχ i j l).sub (hχ' i j l)
  have hdsym : ∀ i j l x, dT χ χ' i j l x = dT χ χ' i l j x := fun i j l x => by
    simp only [dT, hsym i j l x, hsym' i j l x]
  have hJ : ∀ m' r, ‖JS (dT χ χ') (planeWave (Z m' r) (P m' r)) (planeWave (Z' m' r) (P' m' r))
      (planeWave (H m' r) (Q m' r))‖ ≤ W := by
    intro m' r
    obtain ⟨h1, h2, h3, -, hp, hp', hq, hz, hz', hh⟩ := hW m' r
    have c1 : C4LeV (planeWave (Z m' r) (P m' r)) m :=
      c4LeV_mono (c4LeV_pw (c := 3) ht0 hk0 (norm_le_of_nsq_le (by norm_num) (by linarith))
        (hz.trans hsq)) hm
    have c2 : C4LeV (planeWave (Z' m' r) (P' m' r)) m :=
      c4LeV_mono (c4LeV_pw (c := 3) ht0 hk0 (norm_le_of_nsq_le (by norm_num) (by linarith))
        (hz'.trans hsq)) hm
    have c3 : C4LeV (planeWave (H m' r) (Q m' r)) (bS k) :=
      c4LeV_pw (c := 2) le_rfl (by positivity) (norm_le_of_nsq_le (by norm_num) (by linarith))
        (by rw [hh]; nlinarith)
    rw [JS_sub hχ hχ' h1.1.continuous h2.1.continuous h3.1.continuous]
    exact hI _ _ _ h1 h2 h3 c1 c2 c3
  have hF := hB (dT χ χ') hdc hdsym W hJ i j l
  rw [cf_eq_int ha (hds i j l)]
  have hn : ‖(1 / (2 * π) ^ 3 : ℂ)‖ = ((2 * π) ^ 3)⁻¹ := by
    rw [norm_div, norm_one, norm_pow, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, one_div]
  rw [norm_mul, hn, mul_assoc]
  gcongr
  exact hF

/-! ### The choice of `T` (`ε = e^{−4πT}`) -/

lemma numericS {E B0 A ρ : ℝ} (hE : 0 ≤ E) (hB : 0 ≤ B0) (hA : 0 ≤ A) (hρ : 0 < ρ) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ T, T₀ ≤ T →
      (2 * π) ^ 3 * (2 * T + 3) ^ 3 * (((2 * π) ^ 3)⁻¹ * KS *
        (Real.exp (-(4 * π * T)) ^ 2 * E *
          (1 + (2 * (A * (1 + T) ^ 4 * Real.exp (3 * π / 2 * T))) ^ 4) * B0)) ^ 2 ≤ 1 / T ^ 8 ∧
      2 * Real.exp (-(4 * π * T)) * (A * (1 + T) ^ 4 * Real.exp (3 * π / 2 * T)) ≤ ρ := by
  have hKS : 0 ≤ KS := by unfold KS SHGDesignBound3D.KD; norm_num
  set K := 1 + (2 * A) ^ 4 with hK
  have hK0 : 0 ≤ K := by positivity
  set c := ((2 * π) ^ 3)⁻¹ * KS * E * K * B0 with hc
  have hc0 : 0 ≤ c := by positivity
  obtain ⟨T₁, hT₁, h₁⟩ := QuadGradForward3D.exists_T0 ((2 * π) ^ 3 * c ^ 2 * 27) 43
  obtain ⟨T₂, -, h₂⟩ := QuadGradForward3D.exists_T0 (2 * A / ρ) 4
  refine ⟨max T₁ T₂, hT₁.trans (le_max_left _ _), fun T hT => ?_⟩
  have hT0 : 1 ≤ T := hT₁.trans ((le_max_left _ _).trans hT)
  have hTpos : 0 < T := by linarith
  have hpi := Real.pi_gt_three
  set P := 1 + T with hP
  have hP1 : 1 ≤ P := by linarith
  set X := Real.exp (3 * π / 2 * T) with hX
  set ε := Real.exp (-(4 * π * T)) with hε
  have hX1 : 1 ≤ X := Real.one_le_exp (by positivity)
  have hε0 : 0 ≤ ε := (Real.exp_pos _).le
  have hεX : ε * X ≤ Real.exp (-T) := by
    rw [hε, hX, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
  constructor
  · have hm4 : 1 + (2 * (A * P ^ 4 * X)) ^ 4 ≤ K * (P ^ 16 * X ^ 4) := by
      have h1 : 1 ≤ P ^ 16 * X ^ 4 :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ hP1) (one_le_pow₀ hX1)
      have e : (2 * (A * P ^ 4 * X)) ^ 4 = (2 * A) ^ 4 * (P ^ 16 * X ^ 4) := by ring
      have h3 : 0 ≤ (2 * A) ^ 4 := by positivity
      rw [e, hK]; nlinarith
    have hεX4 : ε ^ 2 * X ^ 4 ≤ Real.exp (-T) := by
      have : ε ^ 2 * X ^ 4 = Real.exp (-(2 * π * T)) := by
        rw [hε, hX, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
        congr 1; push_cast; ring
      rw [this]; exact Real.exp_le_exp.mpr (by nlinarith)
    have hin0 : 0 ≤ ((2 * π) ^ 3)⁻¹ * KS *
        (ε ^ 2 * E * (1 + (2 * (A * P ^ 4 * X)) ^ 4) * B0) := by positivity
    have hin : ((2 * π) ^ 3)⁻¹ * KS * (ε ^ 2 * E * (1 + (2 * (A * P ^ 4 * X)) ^ 4) * B0)
        ≤ c * P ^ 16 * Real.exp (-T) := by
      calc _ ≤ ((2 * π) ^ 3)⁻¹ * KS * (ε ^ 2 * E * (K * (P ^ 16 * X ^ 4)) * B0) := by
            gcongr
        _ = c * P ^ 16 * (ε ^ 2 * X ^ 4) := by rw [hc]; ring
        _ ≤ c * P ^ 16 * Real.exp (-T) := by gcongr
    have hsq := pow_le_pow_left₀ hin0 hin 2
    have hpoly : (2 * T + 3) ^ 3 * T ^ 8 ≤ 27 * P ^ 11 := by
      have h1 : 2 * T + 3 ≤ 3 * P := by linarith
      have h2 : T ≤ P := by linarith
      calc (2 * T + 3) ^ 3 * T ^ 8 ≤ (3 * P) ^ 3 * P ^ 8 := by gcongr
        _ = 27 * P ^ 11 := by ring
    have hee : Real.exp (-T) ^ 2 ≤ Real.exp (-T) := by
      rw [sq]
      exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith))
    have hmain := h₁ T ((le_max_left _ _).trans hT)
    rw [le_div_iff₀ (by positivity)]
    calc (2 * π) ^ 3 * (2 * T + 3) ^ 3 * (((2 * π) ^ 3)⁻¹ * KS *
          (ε ^ 2 * E * (1 + (2 * (A * P ^ 4 * X)) ^ 4) * B0)) ^ 2 * T ^ 8
        ≤ (2 * π) ^ 3 * (2 * T + 3) ^ 3 * (c * P ^ 16 * Real.exp (-T)) ^ 2 * T ^ 8 := by
          gcongr
      _ = (2 * π) ^ 3 * c ^ 2 * ((2 * T + 3) ^ 3 * T ^ 8) * P ^ 32 * Real.exp (-T) ^ 2 := by
          ring
      _ ≤ (2 * π) ^ 3 * c ^ 2 * (27 * P ^ 11) * P ^ 32 * Real.exp (-T) := by gcongr
      _ = (2 * π) ^ 3 * c ^ 2 * 27 * P ^ 43 * Real.exp (-T) := by ring
      _ ≤ 1 := hmain
  · have hmain := h₂ T ((le_max_right _ _).trans hT)
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_one hρ] at hmain
    calc 2 * ε * (A * P ^ 4 * X) = 2 * A * P ^ 4 * (ε * X) := by ring
      _ ≤ 2 * A * P ^ 4 * Real.exp (-T) := by gcongr
      _ ≤ ρ := hmain

lemma mS_le {k T : ℝ} (hk : 0 ≤ k) (hT : 0 ≤ T) :
    mS k T ≤ 3 * Real.exp (6 * π * k) * (3 / 2 + 6 * k) ^ 4 * (1 + T) ^ 4 *
      Real.exp (3 * π / 2 * T) := by
  unfold mS
  have e : Real.exp (π * (3 * ((T / 2 + k) + k))) =
      Real.exp (6 * π * k) * Real.exp (3 * π / 2 * T) := by
    rw [← Real.exp_add]; congr 1; ring
  have hkT := mul_nonneg hk hT
  have h1 : 1 + 3 * ((T / 2 + k) + k) ≤ (3 / 2 + 6 * k) * (1 + T) := by
    have : (3 / 2 + 6 * k) * (1 + T) = 3 / 2 + 6 * k + 3 / 2 * T + 6 * (k * T) := by ring
    rw [this]; linarith
  rw [e]
  calc 3 * (Real.exp (6 * π * k) * Real.exp (3 * π / 2 * T)) * (1 + 3 * ((T / 2 + k) + k)) ^ 4
      ≤ 3 * (Real.exp (6 * π * k) * Real.exp (3 * π / 2 * T)) *
          ((3 / 2 + 6 * k) * (1 + T)) ^ 4 := by
        gcongr
    _ = _ := by ring

/-! ### Theorem S -/

lemma integrableOn_sq {g : R3 → ℝ} (hg : Continuous g) : IntegrableOn (fun x => g x ^ 2) cubeQ :=
  ((hg.pow 2).continuousOn.integrableOn_compact isCompact_cubeQc).mono_set
    cubeQ_subset_cubeQc

/-- **Theorem S** (rung R5): the frozen statement of R0 holds. -/
theorem shgStabThmS : SHGStabThmS := by
  intro a ha ha2 M hM k hk hk8
  obtain ⟨r₂, C₃, hr₂, hr₂1, hC₃, hS⟩ := exists_sSharpSize_uncond ha ha2 M hk hk8
  obtain ⟨E, hE, hP⟩ := lemmaPS ha hr₂1 hC₃ hS
  have hpi := Real.pi_pos
  have hL0 : 0 < √(27 * (1 + 36 * M ^ 2)) := Real.sqrt_pos.mpr (by positivity)
  refine ⟨√(27 * (1 + 36 * M ^ 2)) * (16 * π) ^ 4, by positivity, r₂, hr₂, ?_⟩
  intro ρ₀ r₀ hρ₀ hr₀ hρ₀1 hr₀1
  have hk0 := hk.le
  set A := 3 * Real.exp (6 * π * k) * (3 / 2 + 6 * k) ^ 4 with hAdef
  set B0 := bS k with hB0def
  have hA : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B0 := by rw [hB0def]; unfold bS; positivity
  obtain ⟨T₀, hT₀1, hT₀⟩ := numericS hE hB0 hA (lt_min hρ₀ hr₂)
  have h16 : 0 < 16 * π * T₀ := by positivity
  refine ⟨Real.exp (-(16 * π * T₀)), Real.exp_pos _,
    Real.exp_lt_one_iff.mpr (by linarith only [h16]), ?_⟩
  intro χ χo χ' χo' hχ hχo hχ' hχo' δ hδ hδ₀ hD
  have hdiff : ∀ i j l, ContDiff ℝ 4 (fun x => χ i j l x - χ' i j l x) ∧
      tsupport (fun x => χ i j l x - χ' i j l x) ⊆ cubeK a ∧
      ∑ i', ∑ j', ∫ x, lap (pd i' (pd j' (fun x => χ i j l x - χ' i j l x))) x ^ 2 ≤
        36 * M ^ 2 := fun i j l => kClass_diff ha (hχ.1 i j l) (hχ'.1 i j l)
  set T := Real.log (1 / δ) / (16 * π) with hTdef
  have hlog : 16 * π * T₀ ≤ Real.log (1 / δ) := by
    rw [one_div, Real.log_inv, le_neg]
    calc Real.log δ ≤ Real.log (Real.exp (-(16 * π * T₀))) := Real.log_le_log hδ hδ₀
      _ = -(16 * π * T₀) := Real.log_exp _
  have hTT₀ : T₀ ≤ T := by rw [hTdef, le_div_iff₀ (by positivity)]; linarith only [hlog]
  have hT1 : 1 ≤ T := hT₀1.trans hTT₀
  have hT0 : 0 < T := by linarith only [hT1]
  obtain ⟨hnum, hsm⟩ := hT₀ T hTT₀
  set ε := Real.exp (-(4 * π * T)) with hεdef
  have hε0 : 0 < ε := Real.exp_pos _
  have hε4 : ε ^ 4 = δ := by
    rw [hεdef, ← Real.exp_nat_mul]
    have : ((4 : ℕ) : ℝ) * -(4 * π * T) = -Real.log (1 / δ) := by
      rw [hTdef]; field_simp; push_cast; ring
    rw [this, Real.exp_neg, Real.exp_log (by positivity)]; simp
  set m := A * (1 + T) ^ 4 * Real.exp (3 * π / 2 * T) with hmdef
  have hmW : mS k T ≤ m := mS_le hk0 hT0.le
  have hsm0 : 2 * ε * m ≤ ρ₀ := hsm.trans (min_le_left _ _)
  have hsm1 : 2 * ε * m ≤ r₂ := hsm.trans (min_le_right _ _)
  set W := ε ^ 2 * E * (1 + (2 * m) ^ 4) * B0 with hWdef
  have hχc : ∀ i j l, Continuous (χ i j l) := fun i j l => (hχ.1 i j l).1.continuous
  have hχc' : ∀ i j l, Continuous (χ' i j l) := fun i j l => (hχ'.1 i j l).1.continuous
  have hcf : ∀ i j l, ∀ kk : Z3, kn kk < T →
      ‖cf (fun x => χ i j l x - χ' i j l x) kk‖ ≤ ((2 * π) ^ 3)⁻¹ * KS * W := by
    intro i j l kk hkk
    exact norm_cf_diff_le_S ha hk hT0.le hχc hχc' hχ.2 hχ'.2 (fun i j l => (hdiff i j l).2.1)
      hmW (fun E₁ E₂ v₀ h1 h2 h3 c1 c2 c3 =>
        hP ρ₀ r₀ hr₀ hr₀1 χ χo χ' χo' hχ hχo hχ' hχo' δ hδ hD ε hε0 hε4 E₁ E₂ v₀ h1 h2 h3
          m B0 c1 c2 c3 hsm0 hsm1) kk hkk i j l
  have hπ3 : 0 < (2 * π) ^ 3 := by positivity
  have hT8 : 0 < T ^ 8 := by positivity
  have hceil : (2 * (⌈T⌉₊ : ℝ) + 1) ^ 3 ≤ (2 * T + 3) ^ 3 := by
    have := Nat.ceil_lt_add_one hT0.le
    exact pow_le_pow_left₀ (by positivity) (by linarith only [this]) 3
  -- one entry
  have hentry : ∀ i j l, ∫ x in cubeQ, (χ i j l x - χ' i j l x) ^ 2 ≤ (1 + 36 * M ^ 2) / T ^ 8 := by
    intro i j l
    obtain ⟨hd4, hds, hd36⟩ := hdiff i j l
    have hP8 := parseval_split8 ha hd4 hds hT0 (hcf i j l)
    simp only [← Finset.mul_sum] at hP8
    have hP2 : ((2 * π) ^ 3)⁻¹ * ∫ x, (χ i j l x - χ' i j l x) ^ 2 ≤
        (2 * T + 3) ^ 3 * (((2 * π) ^ 3)⁻¹ * KS * W) ^ 2 +
          (T ^ 8)⁻¹ * (((2 * π) ^ 3)⁻¹ * (36 * M ^ 2)) := by
      refine hP8.trans (add_le_add (by gcongr) ?_)
      gcongr
    have hmul := mul_le_mul_of_nonneg_left hP2 hπ3.le
    rw [← mul_assoc, mul_inv_cancel₀ hπ3.ne', one_mul] at hmul
    have hfull : ∫ x, (χ i j l x - χ' i j l x) ^ 2 ≤ (1 + 36 * M ^ 2) / T ^ 8 := by
      calc ∫ x, (χ i j l x - χ' i j l x) ^ 2 ≤ (2 * π) ^ 3 * ((2 * T + 3) ^ 3 *
            (((2 * π) ^ 3)⁻¹ * KS * W) ^ 2 +
            (T ^ 8)⁻¹ * (((2 * π) ^ 3)⁻¹ * (36 * M ^ 2))) := hmul
        _ = (2 * π) ^ 3 * (2 * T + 3) ^ 3 * (((2 * π) ^ 3)⁻¹ * KS * W) ^ 2 +
            36 * M ^ 2 / T ^ 8 := by field_simp
        _ ≤ 1 / T ^ 8 + 36 * M ^ 2 / T ^ 8 := by gcongr
        _ = (1 + 36 * M ^ 2) / T ^ 8 := by ring
    have hQ : ∫ x in cubeQ, (χ i j l x - χ' i j l x) ^ 2 =
        ∫ x, (χ i j l x - χ' i j l x) ^ 2 := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
      have : (fun x => χ i j l x - χ' i j l x) x = 0 :=
        image_eq_zero_of_notMem_tsupport (f := fun x => χ i j l x - χ' i j l x)
          fun h => hx (cubeK_subset_cubeQ ha (hds h))
      simp only at this
      rw [this]; ring
    rw [hQ]; exact hfull
  have hint : ∀ i j l, IntegrableOn (fun x => (χ i j l x - χ' i j l x) ^ 2) cubeQ :=
    fun i j l => integrableOn_sq ((hχc i j l).sub (hχc' i j l))
  have hsum : ∫ x in cubeQ, ∑ i, ∑ j, ∑ l, (χ i j l x - χ' i j l x) ^ 2 ≤
      27 * ((1 + 36 * M ^ 2) / T ^ 8) := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun l _ => hint i j l]
    calc ∑ i, ∫ x in cubeQ, ∑ j, ∑ l, (χ i j l x - χ' i j l x) ^ 2
        = ∑ i, ∑ j, ∑ l, ∫ x in cubeQ, (χ i j l x - χ' i j l x) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => hint i j l]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [integral_finsetSum _ fun l _ => hint i j l]
      _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, ∑ _l : Fin 3, (1 + 36 * M ^ 2) / T ^ 8 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            Finset.sum_le_sum fun l _ => hentry i j l
      _ = 27 * ((1 + 36 * M ^ 2) / T ^ 8) := by simp; ring
  have hT4 : 0 < T ^ 4 := by positivity
  have hsqrt : √(27 * ((1 + 36 * M ^ 2) / T ^ 8)) = √(27 * (1 + 36 * M ^ 2)) / T ^ 4 := by
    rw [← mul_div_assoc, Real.sqrt_div' _ (by positivity), show T ^ 8 = (T ^ 4) ^ 2 by ring,
      Real.sqrt_sq hT4.le]
  have hlogpos : 0 < Real.log (1 / δ) := by linarith only [hlog, h16]
  have hTdef4 : T ^ 4 = Real.log (1 / δ) ^ 4 / (16 * π) ^ 4 := by
    rw [hTdef, div_pow]
  have hrp : Real.log (1 / δ) ^ (-4 : ℝ) = 1 / Real.log (1 / δ) ^ 4 := by
    rw [Real.rpow_neg hlogpos.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, inv_eq_one_div]
  calc √(∫ x in cubeQ, ∑ i, ∑ j, ∑ l, (χ i j l x - χ' i j l x) ^ 2)
      ≤ √(27 * ((1 + 36 * M ^ 2) / T ^ 8)) := Real.sqrt_le_sqrt hsum
    _ = √(27 * (1 + 36 * M ^ 2)) / T ^ 4 := hsqrt
    _ = √(27 * (1 + 36 * M ^ 2)) * (16 * π) ^ 4 * Real.log (1 / δ) ^ (-4 : ℝ) := by
        rw [hrp, hTdef4]; field_simp

end MathlibExt.Analysis.Scattering.SHGTheoremS3D
