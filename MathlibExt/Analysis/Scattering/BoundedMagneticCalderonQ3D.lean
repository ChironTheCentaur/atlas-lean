/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BoundedMagneticCalderonGauge3D
public import MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCurl3D

/-!
# Krupchyk–Uhlmann bounded magnetic Calderón in 3D: recovery of `q` (rung M5c)

Krupchyk–Uhlmann (arXiv:1206.4727, Comm. Math. Phys. 327 (2014)), end of §3: once the two
problems share the magnetic potential `A` (after the gauge of rung M5b), the integral identity
of rung M1 reduces to `∫ (q₂ - q₁) u₁ v = 0`. Inserting the CGOs of rung M4a for `(A, q₁)` and
`(-A, q₂)`, whose phases cancel exactly, and letting `s → ∞` gives `∫ (q₂ - q₁) e^{ix·ξ} = 0`
for every `ξ`; Fourier injectivity gives `q₁ = q₂` a.e. This is published mathematics; the file is
a formalization.

## Main results

* `integral_eq_zero_of_fourier`: an integrable function all of whose Fourier coefficients
  `∫ f e^{ix·ξ}` vanish is `0` a.e.
* `integral_q_exp_eq_zero`: `∫ (q₂ - q₁) e^{ix·ξ} = 0` for every `ξ`, for a common potential.
* `q_ae_eq_of_data` (headline): data inclusion for a common potential gives `q₁ = q₂` a.e.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.BoundedMagneticCalderonQ3D

open MeasureTheory Metric Real Filter Topology Set
open scoped ENNReal
open MathlibExt.Analysis.Scattering.CaroRogersProp24R3Contract
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCGO3D (ez contDiff_ez)
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonAssembly3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonLimit3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonProp33Smooth3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCurl3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCGOPert3D (exists_kuCGO_fixed)

section Est

/-- **The per-`s` estimate for `q`.** If `∫ Qd E (b₁ + r₁)(b₂ + r₂) = 0` with `|E| = 1`,
`|Qd| ≤ 2Q₀`, then `|∫ Qd b₁ b₂ E| ≤ 2Q₀ (‖r₁‖‖b₂‖ + ‖b₁‖‖r₂‖ + ‖r₁‖‖r₂‖)`. -/
theorem q_estimate {Q₀ : ℝ} {Qd E b₁ b₂ r₁ r₂ : R3 → ℂ} (hQ : 0 ≤ Q₀)
    (hE : ∀ x, ‖E x‖ = 1) (hEm : AEStronglyMeasurable E volume)
    (hQd : ∀ x, ‖Qd x‖ ≤ 2 * Q₀) (hQdm : AEStronglyMeasurable Qd volume)
    (hb₁ : MemLp b₁ 2 volume) (hb₂ : MemLp b₂ 2 volume) (hr₁ : MemLp r₁ 2 volume)
    (hr₂ : MemLp r₂ 2 volume)
    (hid : ∫ x, Qd x * E x * (b₁ x + r₁ x) * (b₂ x + r₂ x) = 0) :
    ‖∫ x, Qd x * (b₁ x * b₂ x) * E x‖ ≤
      2 * Q₀ * (N2 r₁ * N2 b₂ + N2 b₁ * N2 r₂ + N2 r₁ * N2 r₂) := by
  have hc : AEStronglyMeasurable (fun x ↦ Qd x * E x) volume := hQdm.mul hEm
  have hcb : ∀ x, ‖Qd x * E x‖ ≤ 2 * Q₀ := fun x ↦ by rw [norm_mul, hE x, mul_one]; exact hQd x
  have i0 := integrable_bdd_mul hc hcb hb₁ hb₂
  have i1 := integrable_bdd_mul hc hcb hr₁ hb₂
  have i2 := integrable_bdd_mul hc hcb hb₁ hr₂
  have i3 := integrable_bdd_mul hc hcb hr₁ hr₂
  set Y : R3 → ℂ := fun x ↦ Qd x * E x * (r₁ x * b₂ x) + Qd x * E x * (b₁ x * r₂ x) +
    Qd x * E x * (r₁ x * r₂ x) with hY
  have iY : Integrable Y volume := (i1.add i2).add i3
  have hsplit : ∫ x, Qd x * E x * (b₁ x + r₁ x) * (b₂ x + r₂ x) =
      (∫ x, Qd x * (b₁ x * b₂ x) * E x) + ∫ x, Y x := by
    rw [← integral_add (i0.congr (Eventually.of_forall fun x ↦ by ring)) iY]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp only [hY]; ring)
  have hmain : ∫ x, Qd x * (b₁ x * b₂ x) * E x = -∫ x, Y x := by
    rw [hsplit] at hid; linear_combination hid
  rw [hmain, norm_neg]
  have hQ2 : 0 ≤ 2 * Q₀ := by linarith
  have p1 := integral_pair_le hr₁ hb₂ hQ2
  have p2 := integral_pair_le hb₁ hr₂ hQ2
  have p3 := integral_pair_le hr₁ hr₂ hQ2
  have p := integral_add_le (integral_add_le p1 p2) p3
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
    (Eventually.of_forall fun x ↦ norm_nonneg _) p.1 (Eventually.of_forall fun x ↦ ?_)).trans
    (p.2.trans (le_of_eq (by ring))))
  simp only [hY]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add_left (norm_add_le (Qd x * E x * (r₁ x * b₂ x))
    (Qd x * E x * (b₁ x * r₂ x))) _).trans ?_
  have t : ∀ u v : ℂ, ‖Qd x * E x * (u * v)‖ ≤ 2 * Q₀ * (‖u‖ * ‖v‖) := fun u v ↦ by
    rw [norm_mul, norm_mul u v]; exact mul_le_mul_of_nonneg_right (hcb x) (by positivity)
  linarith [t (r₁ x) (b₂ x), t (b₁ x) (r₂ x), t (r₁ x) (r₂ x)]

end Est

section Phase

/-- **The phases cancel** for a common potential:
`kuPhase ζ₀ 1 ε A + kuPhase (-ζ₀) 1 ε (-A) = 0`. -/
theorem kuPhase_add_kuPhase_neg_self {ζ0 : Fin 3 → ℂ} (hζ : IsCRZeta ζ0 1) {R ε : ℝ}
    (hε : 0 < ε) {A : Fin 3 → R3 → ℂ} (hA : ∀ j, IsBddMagPot R (A j)) (x : R3) :
    kuPhase ζ0 1 ε A x + kuPhase (-ζ0) 1 ε (-A) x = 0 := by
  rw [kuPhase_add_kuPhase_neg hζ hε hA hA x]
  simp [cauchyPhase_eq]

end Phase

section Inj

open SchwartzMap FourierTransform

/-- **Fourier injectivity on `L¹`**: if `∫ f e^{ix·ξ} = 0` for every `ξ`, then `f = 0` a.e. -/
theorem ae_eq_zero_of_fourier {f : R3 → ℂ} (hf : Integrable f volume)
    (h : ∀ ξ : R3, ∫ x, f x * Complex.exp (Complex.I * ∑ i, (ξ i : ℂ) * (x i : ℂ)) = 0) :
    ∀ᵐ x, f x = 0 := by
  have hF : ∀ ξ, 𝓕 f ξ = 0 := fun ξ ↦ by
    have := fourier_eq_fW (fun _ ↦ f) 0 ξ
    simp only [fW] at this
    rw [this, h]
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero (hf.locallyIntegrable) fun g hg hgs ↦ ?_
  set φ : R3 → ℂ := fun x ↦ (g x : ℂ) with hφ
  have hφd : ContDiff ℝ (⊤ : ℕ∞) φ := Complex.ofRealCLM.contDiff.comp hg
  have hφs : HasCompactSupport φ := hgs.comp_left Complex.ofReal_zero
  set Φ : 𝓢(R3, ℂ) := hφs.toSchwartzMap hφd with hΦ
  set ψ : 𝓢(R3, ℂ) := 𝓕⁻ Φ with hψ
  have hpt : ∀ x, φ x = 𝓕 ψ x := fun x ↦ by
    rw [hψ, fourier_fourierInv_eq Φ]; rfl
  calc ∫ x, g x • f x = ∫ x, f x * 𝓕 ψ x := integral_congr_ae (Eventually.of_forall fun x ↦ by
        change g x • f x = f x * 𝓕 ψ x
        rw [← hpt, Complex.real_smul, mul_comm])
    _ = ∫ ξ, 𝓕 f ξ * ψ ξ := integral_mul_fourier_schwartz hf ψ
    _ = 0 := by simp [hF]

end Inj

section Frame

/-- For every `ξ` there is an admissible `ζ₀` (`ζ₀·ζ₀ = 0`, `|Re ζ₀| = |Im ζ₀| = 1`) with
`ξ ⊥ Re ζ₀, Im ζ₀`. -/
theorem exists_frame (ξ : R3) : ∃ ζ0 : Fin 3 → ℂ, IsCRZeta ζ0 1 ∧
    ∑ j, ξ j * (ζ0 j).re = 0 ∧ ∑ j, ξ j * (ζ0 j).im = 0 := by
  rcases (Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ sq_nonneg (ξ j)).lt_or_eq with hξ | hξ
  · set η : Fin 3 → ℝ := fun j ↦ ξ j
    have key : ∀ k : Fin 3, ∑ j, cr η (Pi.single k 1) j ^ 2 = (∑ j, η j ^ 2) - η k ^ 2 := by
      intro k
      rw [sum_cr_sq]
      simp [Pi.single_apply]
    have hpos : ∃ k : Fin 3, 0 < ∑ j, cr η (Pi.single k 1) j ^ 2 := by
      by_contra hn
      push Not at hn
      have h0 := hn 0; have h1 := hn 1; have h2 := hn 2
      rw [key] at h0 h1 h2
      simp only [Fin.sum_univ_three] at h0 h1 h2 hξ
      nlinarith [sq_nonneg (η 0), sq_nonneg (η 1), sq_nonneg (η 2)]
    obtain ⟨k, hk⟩ := hpos
    exact ⟨_, isCRZeta_frame (ξ := η) hξ hk (sum_mul_cr_left η _) (σ := 1) (by norm_num)⟩
  · have h0 : ∀ i, ξ i = 0 := fun i ↦ by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun j (_ : j ∈ Finset.univ) ↦
        sq_nonneg (ξ j)).1 hξ.symm i (Finset.mem_univ _)
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    have e : ∑ j, (Pi.single 0 1 : Fin 3 → ℝ) j ^ 2 = 1 := by simp [Fin.sum_univ_three]
    have e' : ∑ j, (Pi.single 1 1 : Fin 3 → ℝ) j ^ 2 = 1 := by simp [Fin.sum_univ_three]
    obtain ⟨hz, -, -⟩ := isCRZeta_frame (ξ := Pi.single 0 1) (v := Pi.single 1 1)
      (by rw [e]; norm_num) (by rw [e']; norm_num) (by simp [Fin.sum_univ_three]) (σ := 1)
      (by norm_num)
    exact ⟨_, hz, by simp [h0], by simp [h0]⟩

end Frame

section Limit

open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonIdentity3D
  (magnetic_integral_identity IsGlobalH1 memLp_two_of_test continuous_pd hasCompactSupport_pd)

/-- **The `q` limit.** For a common potential `A`, insert the CGOs for `(A, q₁)` and
`(-A, q₂)` into the integral identity: `∫ (q₂ - q₁) χ²e^{Φ₁ + Φ₂} e^{ix·ξ} → 0` as `s → ∞`. -/
theorem tendsto_cgo_q_integral {R R' a Q₀ : ℝ} (hR : 0 < R) (hRR' : R < R') (ha : 0 ≤ a)
    (hQ : 0 ≤ Q₀) {A : Fin 3 → R3 → ℂ} {q₁ q₂ : R3 → ℂ}
    (hA : ∀ j, IsBddMagPot R (A j)) (hq₁ : IsBddMagPot R q₁) (hq₂ : IsBddMagPot R q₂)
    (hAa : ∀ j x, ‖A j x‖ ≤ a) (hq₁a : ∀ x, ‖q₁ x‖ ≤ Q₀) (hq₂a : ∀ x, ‖q₂ x‖ ≤ Q₀)
    (hdata : ExteriorMagDataSubset R R' A q₁ A q₂)
    {ζ0 : Fin 3 → ℂ} (hζ0 : IsCRZeta ζ0 1) {ξ : R3}
    (hr : ∑ j, ξ j * (ζ0 j).re = 0) (hi : ∑ j, ξ j * (ζ0 j).im = 0) :
    Tendsto (fun s ↦ ∫ x, (q₂ x - q₁ x) *
        (cgoAmp (hR.trans hRR') (kuPhase ζ0 1 (kuScale s) A) x *
          cgoAmp (hR.trans hRR') (kuPhase (-ζ0) 1 (kuScale s) (-A)) x) *
        Complex.exp (Complex.I * ∑ j, (ξ j : ℂ) * (x j : ℂ))) atTop (𝓝 0) := by
  have hR' : 0 < R' := hR.trans hRR'
  obtain ⟨C₀, hC₀, hspec⟩ := kuPhase_spec R
  obtain ⟨Mχ, hMχ, hamp⟩ := exists_cgoAmp_bounds hR'
  have hB : 0 ≤ Real.sqrt (nsq ξ) := Real.sqrt_nonneg _
  obtain ⟨C, S, K₁, K₂, hC, hS, hK₁, hK₂, hcgo⟩ :=
    exists_kuCGO_fixed R R' a Q₀ (Real.sqrt (nsq ξ)) hR' ha hQ hB
  have hAn : ∀ j, IsBddMagPot R ((-A) j) := fun j ↦
    ⟨(hA j).1.neg, by filter_upwards [(hA j).2] with x hx h; simp [hx h]⟩
  have hAna : ∀ j x, ‖(-A) j x‖ ≤ a := fun j x ↦ by simpa using hAa j x
  have hloc : ∀ {A : Fin 3 → R3 → ℂ}, (∀ j, IsBddMagPot R (A j)) →
      ∀ j, LocallyIntegrable (A j) volume := fun h j ↦ (h j).1.locallyIntegrable (by norm_num)
  set V := (volume (closedBall (0 : R3) (R' + 2))).toReal ^ (1 / 2 : ℝ) with hV
  have hV0 : 0 ≤ V := by positivity
  set β := Real.exp (C₀ * a) * V with hβ
  have hβ0 : 0 ≤ β := by positivity
  set δ₁ : ℝ → ℝ := fun e ↦ ∑ j, (eLpNorm (fun x ↦ A j x - kuMoll e A j x) 2 volume).toReal
    with hδ₁
  set δ₂ : ℝ → ℝ := fun e ↦ ∑ j, (eLpNorm (fun x ↦ (-A) j x - kuMoll e (-A) j x) 2
    volume).toReal with hδ₂
  set ρ₁ : ℝ → ℝ := fun s ↦ C * (K₁ * δ₁ (kuScale s) + K₂ * ((kuScale s)⁻¹ ^ 2 / s)) with hρ₁
  set ρ₂ : ℝ → ℝ := fun s ↦ C * (K₁ * δ₂ (kuScale s) + K₂ * ((kuScale s)⁻¹ ^ 2 / s)) with hρ₂
  have t₁ : Tendsto ρ₁ atTop (𝓝 0) := (tendsto_cgo_bounds (tendsto_kuMoll_defect hA) C K₁ K₂).1
  have t₂ : Tendsto ρ₂ atTop (𝓝 0) := (tendsto_cgo_bounds (tendsto_kuMoll_defect hAn) C K₁ K₂).1
  have hF : Tendsto (fun s ↦ 2 * Q₀ * (ρ₁ s * β + β * ρ₂ s + ρ₁ s * ρ₂ s)) atTop (𝓝 0) := by
    have := (((t₁.mul_const β).add (t₂.const_mul β)).add (t₁.mul t₂)).const_mul (2 * Q₀)
    simpa using this
  refine squeeze_zero_norm' ?_ hF
  filter_upwards [eventually_ge_atTop (max S (Real.sqrt (nsq ξ) / 2))] with s hs
  have hsS : S ≤ s := (le_max_left _ _).trans hs
  have hs1 : 1 ≤ s := hS.trans hsS
  have hs0 : 0 < s := by linarith
  have hsB : Real.sqrt (nsq ξ) / 2 ≤ s := (le_max_right _ _).trans hs
  have hsq : nsq ξ / 4 ≤ s ^ 2 := by
    have := Real.sq_sqrt (nsq_nonneg (ξ := ξ)); nlinarith
  have hε := kuScale_pos hs0
  have hε1 := kuScale_le_one hs1
  -- the two CGOs
  obtain ⟨r₁, G₁, hr₁, -, hw₁, hsol₁⟩ := hcgo ζ0 (zeta1 ζ0 ξ s) s (kuScale s) hsS hζ0
    (isCRZeta_zeta1 hζ0 hr hi hs0 hsq) (fun j ↦ norm_zeta1_sub_le hζ0 hsB j) hε hε1 A q₁ hA
    hq₁.1 hAa hq₁a
  obtain ⟨r₂, G₂, hr₂, -, hw₂, hsol₂⟩ := hcgo (-ζ0) (zeta2 ζ0 ξ s) s (kuScale s) hsS
    (isCRZeta_neg hζ0) (isCRZeta_zeta2 hζ0 hr hi hs0 hsq) (fun j ↦ norm_zeta2_sub_le hζ0 hsB j)
    hε hε1 (-A) q₂ hAn hq₂.1 hAna hq₂a
  obtain ⟨hΦ₁s, -, hΦ₁b, hΦ₁d, -⟩ := hspec ζ0 1 (kuScale s) a A hζ0 hε hε1 (hloc hA)
    (fun j ↦ (hA j).2) hAa
  obtain ⟨hΦ₂s, -, hΦ₂b, hΦ₂d, -⟩ := hspec (-ζ0) 1 (kuScale s) a (-A) (isCRZeta_neg hζ0) hε
    hε1 (hloc hAn) (fun j ↦ (hAn j).2) hAna
  obtain ⟨hb₁n, -, hb₁0, -⟩ := hamp _ hΦ₁s _ _ hΦ₁b hΦ₁d
  obtain ⟨hb₂n, -, hb₂0, -⟩ := hamp _ hΦ₂s _ _ hΦ₂b hΦ₂d
  have hb₁t := isTest_cgoAmp hR' hΦ₁s
  have hb₂t := isTest_cgoAmp hR' hΦ₂s
  have hexp : 0 ≤ Real.exp (C₀ * a) := (Real.exp_pos _).le
  obtain ⟨hb₁m, hb₁N⟩ := N2_le_of_bound hb₁t.1.continuous.aestronglyMeasurable hexp hb₁n hb₁0
  obtain ⟨hb₂m, hb₂N⟩ := N2_le_of_bound hb₂t.1.continuous.aestronglyMeasurable hexp hb₂n hb₂0
  -- the identity, with the magnetic terms gone
  have hr₁H : IsGlobalH1 r₁ (fun j ↦ G₁ j) := ⟨Lp.memLp r₁, fun j ↦ Lp.memLp (G₁ j), hw₁⟩
  have hr₂H : IsGlobalH1 r₂ (fun j ↦ G₂ j) := ⟨Lp.memLp r₂, fun j ↦ Lp.memLp (G₂ j), hw₂⟩
  have hu₁ := cgo_hasWeakGradIn (ζ := zeta1 ζ0 ξ s) hb₁t hr₁H R'
  have he₁ := magForm_of_isMagSol (hsol₁ R' le_rfl) hu₁
  have hv := cgo_hasWeakGradIn (ζ := zeta2 ζ0 ξ s) hb₂t hr₂H R'
  have hev := magForm_of_isMagSol (hsol₂ R' le_rfl) hv
  have hI := magnetic_integral_identity hR hRR' hA hA hq₁ hq₂ hdata hu₁ he₁ hv hev
  simp only [sub_self, zero_mul, add_zero, integral_zero, Finset.sum_const_zero,
    zero_add] at hI
  have key := q_estimate (Qd := fun x ↦ q₂ x - q₁ x)
    (E := fun x ↦ ez (-zeta1 ζ0 ξ s) x * ez (-zeta2 ζ0 ξ s) x) (r₁ := r₁) (r₂ := r₂) hQ
    (fun x ↦ by
      rw [ez_zeta1_mul_ez_zeta2, Complex.norm_exp]
      simp [Complex.mul_re])
    (((contDiff_ez _).continuous.mul (contDiff_ez _).continuous).aestronglyMeasurable)
    (fun x ↦ (norm_sub_le _ _).trans (by linarith [hq₁a x, hq₂a x]))
    (hq₂.1.aestronglyMeasurable.sub hq₁.1.aestronglyMeasurable)
    hb₁m hb₂m (Lp.memLp r₁) (Lp.memLp r₂)
    (by
      refine Eq.trans ?_ hI
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      beta_reduce
      ring)
  have eI : (∫ x, (q₂ x - q₁ x) *
        (cgoAmp (hR.trans hRR') (kuPhase ζ0 1 (kuScale s) A) x *
          cgoAmp (hR.trans hRR') (kuPhase (-ζ0) 1 (kuScale s) (-A)) x) *
        Complex.exp (Complex.I * ∑ j, (ξ j : ℂ) * (x j : ℂ))) =
      ∫ x, (q₂ x - q₁ x) *
        (cgoAmp hR' (kuPhase ζ0 1 (kuScale s) A) x *
          cgoAmp hR' (kuPhase (-ζ0) 1 (kuScale s) (-A)) x) *
        (ez (-zeta1 ζ0 ξ s) x * ez (-zeta2 ζ0 ξ s) x) := by
    congr 1; funext x; rw [ez_zeta1_mul_ez_zeta2]
  rw [eI]
  refine key.trans ?_
  rw [N2_coe, N2_coe]
  have n1 := N2_nonneg (cgoAmp hR' (kuPhase ζ0 1 (kuScale s) A))
  have n2 := N2_nonneg (cgoAmp hR' (kuPhase (-ζ0) 1 (kuScale s) (-A)))
  have m1 := norm_nonneg r₁
  have m2 := norm_nonneg r₂
  have hQ2 : 0 ≤ 2 * Q₀ := by linarith
  refine mul_le_mul_of_nonneg_left ?_ hQ2
  have a1 : ‖r₁‖ ≤ ρ₁ s := hr₁
  have a2 : ‖r₂‖ ≤ ρ₂ s := hr₂
  have c1 : 0 ≤ ρ₁ s := m1.trans a1
  gcongr

/-- **Fourier coefficients of `q₂ - q₁` vanish** for a common potential (KU end of §3). -/
theorem integral_q_exp_eq_zero {R R' a Q₀ : ℝ} (hR : 0 < R) (hRR' : R < R') (ha : 0 ≤ a)
    (hQ : 0 ≤ Q₀) {A : Fin 3 → R3 → ℂ} {q₁ q₂ : R3 → ℂ}
    (hA : ∀ j, IsBddMagPot R (A j)) (hq₁ : IsBddMagPot R q₁) (hq₂ : IsBddMagPot R q₂)
    (hAa : ∀ j x, ‖A j x‖ ≤ a) (hq₁a : ∀ x, ‖q₁ x‖ ≤ Q₀) (hq₂a : ∀ x, ‖q₂ x‖ ≤ Q₀)
    (hdata : ExteriorMagDataSubset R R' A q₁ A q₂) (ξ : R3) :
    ∫ x, (q₂ x - q₁ x) * Complex.exp (Complex.I * ∑ j, (ξ j : ℂ) * (x j : ℂ)) = 0 := by
  obtain ⟨ζ0, hζ0, hr, hi⟩ := exists_frame ξ
  have hL := tendsto_cgo_q_integral hR hRR' ha hQ hA hq₁ hq₂ hAa hq₁a hq₂a hdata hζ0 hr hi
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hL
  filter_upwards [eventually_gt_atTop 0] with s hs
  refine integral_congr_ae ?_
  filter_upwards [hq₁.2, hq₂.2] with x h1 h2
  by_cases hx : x ∈ closedBall (0 : R3) R
  · have hxb : x ∈ ball (0 : R3) (R' + 1) := closedBall_subset_ball (by linarith) hx
    rw [cgoAmp_eqOn (hR.trans hRR') _ hxb, cgoAmp_eqOn (hR.trans hRR') _ hxb, ← Complex.exp_add,
      kuPhase_add_kuPhase_neg_self hζ0 (kuScale_pos hs) hA x, Complex.exp_zero, mul_one]
  · simp [h1 hx, h2 hx]

/-- **Recovery of `q` for a common potential**: the data inclusion gives `q₁ = q₂` a.e. -/
theorem q_ae_eq_of_data {R R' a Q₀ : ℝ} (hR : 0 < R) (hRR' : R < R') (ha : 0 ≤ a)
    (hQ : 0 ≤ Q₀) {A : Fin 3 → R3 → ℂ} {q₁ q₂ : R3 → ℂ}
    (hA : ∀ j, IsBddMagPot R (A j)) (hq₁ : IsBddMagPot R q₁) (hq₂ : IsBddMagPot R q₂)
    (hAa : ∀ j x, ‖A j x‖ ≤ a) (hq₁a : ∀ x, ‖q₁ x‖ ≤ Q₀) (hq₂a : ∀ x, ‖q₂ x‖ ≤ Q₀)
    (hdata : ExteriorMagDataSubset R R' A q₁ A q₂) :
    ∀ᵐ x, q₁ x = q₂ x := by
  have h := ae_eq_zero_of_fourier
    ((integrable_of_isBddMagPot hq₂).sub (integrable_of_isBddMagPot hq₁))
    (integral_q_exp_eq_zero hR hRR' ha hQ hA hq₁ hq₂ hAa hq₁a hq₂a hdata)
  filter_upwards [h] with x hx
  exact (sub_eq_zero.1 hx).symm

end Limit

section Headline

/-- **Krupchyk–Uhlmann (2014), `n = 3`, with everywhere representatives.** Bounded complex
potentials, zero off `closedBall 0 R` and bounded at every point, whose data satisfy the one-way
inclusion, have equal curls and `q₁ = q₂` a.e. (M4d + M5a + M5b + M5c.) -/
theorem curl_and_q_of_data {R R' a Q₀ : ℝ} (hR : 0 < R) (hRR' : R < R') (ha : 0 ≤ a)
    (hQ : 0 ≤ Q₀) {A₁ A₂ : Fin 3 → R3 → ℂ} {q₁ q₂ : R3 → ℂ}
    (hA₁ : ∀ j, IsBddMagPot R (A₁ j)) (hA₂ : ∀ j, IsBddMagPot R (A₂ j))
    (hq₁ : IsBddMagPot R q₁) (hq₂ : IsBddMagPot R q₂)
    (hm₁ : ∀ j, StronglyMeasurable (A₁ j)) (hm₂ : ∀ j, StronglyMeasurable (A₂ j))
    (hA₁a : ∀ j x, ‖A₁ j x‖ ≤ a) (hA₂a : ∀ j x, ‖A₂ j x‖ ≤ a)
    (hs₁ : ∀ j x, x ∉ closedBall (0 : R3) R → A₁ j x = 0)
    (hs₂ : ∀ j x, x ∉ closedBall (0 : R3) R → A₂ j x = 0)
    (hq₁a : ∀ x, ‖q₁ x‖ ≤ Q₀) (hq₂a : ∀ x, ‖q₂ x‖ ≤ Q₀)
    (hdata : ExteriorMagDataSubset R R' A₁ q₁ A₂ q₂) :
    CurlEqDistr A₁ A₂ ∧ ∀ᵐ x, q₁ x = q₂ x := by
  have hcurl := curlEqDistr_of_data hR hRR' ha hQ hA₁ hA₂ hq₁ hq₂ hA₁a hA₂a hq₁a hq₂a hdata
  have hdata' := BoundedMagneticCalderonGauge3D.exteriorMagDataSubset_common_of_curl hR.le hm₁ hm₂
    hA₁a hA₂a hs₁ hs₂ hcurl hq₂.1 hdata
  exact ⟨hcurl, q_ae_eq_of_data hR hRR' ha hQ hA₁ hq₁ hq₂ hA₁a hq₁a hq₂a hdata'⟩

end Headline

end MathlibExt.Analysis.Scattering.BoundedMagneticCalderonQ3D
