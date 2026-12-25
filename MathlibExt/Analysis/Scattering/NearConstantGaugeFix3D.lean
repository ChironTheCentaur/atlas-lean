/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D
public import MathlibExt.Analysis.Scattering.NearConstantLogStabilityFix3D

/-!
# A gauge that fixes the measured cube (rung T2-L4)

Paper `PAPER_PROOF_T2.md` §4 (two-sided follow-up to `log_stability`), in a simplified form:
the change of coordinates is `Φ = id + χ_η w`, where `w` is the `C⁶` representative of the
corrector and `χ_η` is a cutoff equal to `1` on `Q_{L-4η}` and to `0` wherever some
`|x_j| ≥ L/2 - η`. So `Φ` is the identity on a neighbourhood of `∂Q_L`.

* `SSmall`, `fixCut`: the cutoff at scale `η`, with `‖D^k χ_η‖ ≤ C η^{-k}`.
* `norm_iteratedFDeriv_cut_mul_le`: Leibniz, `χ_η w` is `C⁶`-small uniformly in `η` once the
  derivatives of `w` of order `k ≤ 5` are `O(η^{6-k})` on the transition collar.
* `srcDiv_eq_zero_of_cut_eq_one`: where `χ = 1` the source divergence vanishes (`Y_j` is a
  weak `(1 + P)`-solution), for any cutoff.
* `abs_srcDiv_le_gen`: a pointwise bound for the source divergence of `id + v`.

The divergence is bounded crudely (`|div| ≤ C δ` on a collar of volume `O(η)`); this costs the
exponent (`ε^{1/90}` here against `ε^{1/18}` on paper) but needs neither the vanishing of `P` to
high order on `∂Q_L` nor the classical form of the corrector equation.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter Module Topology
open scoped ENNReal NNReal RealInnerProductSpace Matrix ContDiff

namespace MathlibExt.Analysis.Scattering.NearConstantGaugeFix3D

open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D hiding closedBox3
open MathlibExt.Analysis.Scattering.NearConstantLocalUniqueness3D
open MathlibExt.Analysis.Scattering.NearConstantSmallNorm3D
open MathlibExt.Analysis.Scattering.NearConstantDtNGap3D
open MathlibExt.Analysis.Scattering.NearConstantGaugeError3D
open MathlibExt.Analysis.Scattering.NearConstantCoordinates3D
open MathlibExt.Analysis.Scattering.CubeDiffeoPush3D
open MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D
open MathlibExt.Analysis.Scattering.NearConstantFourier3D (hatH)
open MathlibExt.Analysis.Scattering.NearConstantPushGap3D (divCol continuous_divCol
  sum_integral_eq_neg_divCol norm_sum_hatH_le_of_ball abs_bilin_push_sub_one_le)

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The standard basis of `ℝ³`. -/
local notation "𝐞" => fun i : Fin 3 => (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3))

/-! ### The cutoff at scale `η` -/

section Cutoff
/-- `f` is smooth with `‖D^k f‖ ≤ c ι^k` for `k ≤ n` (a cutoff at scale `1/ι`). -/
def SSmall (n : ℕ) (c ι : ℝ) (f : R3 → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ k ≤ n, ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ c * ι ^ k

theorem SSmall.mul {n : ℕ} {a b ι : ℝ} {f g : R3 → ℝ} (hf : SSmall n a ι f) (hg : SSmall n b ι g)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hι : 0 ≤ ι) :
    SSmall n (2 ^ n * (a * b)) ι (fun x => f x * g x) := by
  refine ⟨hf.1.mul hg.1, fun k hk x => ?_⟩
  refine (norm_iteratedFDeriv_mul_le hf.1 hg.1 x (by exact_mod_cast le_top)).trans ?_
  have hterm : ∀ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ *
      ‖iteratedFDeriv ℝ (k - i) g x‖ ≤ (k.choose i : ℝ) * (a * b * ι ^ k) := by
    intro i hi
    have hi' : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have h1 := hf.2 i (hi'.trans hk) x
    have h2 := hg.2 (k - i) ((Nat.sub_le k i).trans hk) x
    have hp : ι ^ i * ι ^ (k - i) = ι ^ k := by rw [← pow_add, Nat.add_sub_cancel' hi']
    have := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (k - i) g x‖
        = (k.choose i : ℝ) * (‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (k - i) g x‖) := by ring
      _ ≤ (k.choose i : ℝ) * (a * ι ^ i * (b * ι ^ (k - i))) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = (k.choose i : ℝ) * (a * b * ι ^ k) := by rw [← hp]; ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul]
  have hs : ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) = 2 ^ k := by
    exact_mod_cast Nat.sum_range_choose k
  rw [hs]
  have h2 : (2 : ℝ) ^ k ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hk
  have h0 : 0 ≤ a * b * ι ^ k := by positivity
  nlinarith

/-- The derivatives of `smoothTransition` are bounded. -/
theorem exists_bound_smoothTransition (n : ℕ) :
    ∃ S : ℝ, 1 ≤ S ∧ ∀ k ≤ n, ∀ t : ℝ, ‖iteratedFDeriv ℝ k Real.smoothTransition t‖ ≤ S := by
  have hk : ∀ k : ℕ, ∃ C : ℝ, ∀ t, ‖iteratedFDeriv ℝ k Real.smoothTransition t‖ ≤ C := by
    intro k
    have hc : Continuous (iteratedFDeriv ℝ k Real.smoothTransition) :=
      (Real.smoothTransition.contDiff (n := ⊤)).continuous_iteratedFDeriv
        (by exact_mod_cast le_top)
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hc.continuousOn
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · refine ⟨1, fun t => ?_⟩
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs,
        abs_of_nonneg (Real.smoothTransition.nonneg t)]
      exact Real.smoothTransition.le_one t
    refine ⟨max C 0, fun t => ?_⟩
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · exact (hC t ht).trans (le_max_left _ _)
    · have hz : iteratedFDeriv ℝ k Real.smoothTransition t = 0 := by
        rcases not_and_or.1 ht with h | h
        · push Not at h
          have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
            Filter.eventually_of_mem (Iio_mem_nhds h) fun u hu =>
              Real.smoothTransition.zero_of_nonpos (le_of_lt hu)
          rw [(EventuallyEq.iteratedFDeriv ℝ hev k).eq_of_nhds, iteratedFDeriv_const_of_ne hk0.ne']
          rfl
        · push Not at h
          have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) :=
            Filter.eventually_of_mem (Ioi_mem_nhds h) fun u hu =>
              Real.smoothTransition.one_of_one_le (le_of_lt hu)
          rw [(EventuallyEq.iteratedFDeriv ℝ hev k).eq_of_nhds, iteratedFDeriv_const_of_ne hk0.ne']
          rfl
      rw [hz, norm_zero]; exact le_max_right _ _
  choose C hC using hk
  refine ⟨∑ k ∈ Finset.range (n + 1), max (C k) 0 + 1, ?_, fun k hk t => ?_⟩
  · have := Finset.sum_nonneg (s := Finset.range (n + 1)) fun k _ => le_max_right (C k) 0
    linarith
  · have hs := Finset.single_le_sum (f := fun i => max (C i) 0) (fun _ _ => le_max_right _ _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
    have := (hC k t).trans (le_max_left (C k) 0)
    linarith

/-- One factor `x ↦ smoothTransition (α + β x_j)` of the cube cutoff. -/
theorem sSmall_factor {n : ℕ} {S : ℝ}
    (hS : ∀ k ≤ n, ∀ t : ℝ, ‖iteratedFDeriv ℝ k Real.smoothTransition t‖ ≤ S)
    (α β ι : ℝ) (hβ : |β| ≤ ι) (j : Fin 3) :
    SSmall n S ι (fun x : R3 => Real.smoothTransition (α + β * x j)) := by
  set g : R3 →L[ℝ] ℝ := β • (EuclideanSpace.proj j : R3 →L[ℝ] ℝ)
  have hg : ‖g‖ ≤ ι := by
    refine (norm_smul_le β (EuclideanSpace.proj j : R3 →L[ℝ] ℝ)).trans ?_
    have h1 : ‖(EuclideanSpace.proj j : R3 →L[ℝ] ℝ)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
        rw [one_mul]
        exact PiLp.norm_apply_le x j
    rw [Real.norm_eq_abs]
    nlinarith [abs_nonneg β, norm_nonneg (EuclideanSpace.proj j : R3 →L[ℝ] ℝ)]
  have hs : ContDiff ℝ ∞ fun u : ℝ => Real.smoothTransition (α + u) :=
    (Real.smoothTransition.contDiff (n := ⊤)).comp (contDiff_const.add contDiff_id)
  have heq : (fun x : R3 => Real.smoothTransition (α + β * x j)) =
      (fun u : ℝ => Real.smoothTransition (α + u)) ∘ g := by
    funext x; simp [g]
  rw [heq]
  refine ⟨hs.comp g.contDiff, fun k hk x => ?_⟩
  rw [g.iteratedFDeriv_comp_right hs x (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [iteratedFDeriv_comp_add_left, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hι : 0 ≤ ι := (abs_nonneg β).trans hβ
  exact mul_le_mul (hS k hk _) (pow_le_pow_left₀ (norm_nonneg _) hg k) (by positivity)
    ((norm_nonneg _).trans (hS k hk 0))


/-- **Leibniz with a cutoff at scale `1/ι`.** If `χ` is locally constant off `Z` and on `Z` the
derivatives of `w` of order `k ≤ 5` are at most `M ι^{k-6}`, then `χ w` is `C⁶`-small with
constant `64 c (A + M)`, independent of `ι ≥ 1`. -/
theorem norm_iteratedFDeriv_cut_mul_le {c ι A M : ℝ} {χ w : R3 → ℝ} (hχ : SSmall 6 c ι χ)
    (hι : 1 ≤ ι) (hw : ContDiff ℝ 6 w) (hA : ∀ k ≤ 6, ∀ x, ‖iteratedFDeriv ℝ k w x‖ ≤ A)
    {Z : Set R3} (hloc : ∀ x, x ∉ Z → ∀ k, 1 ≤ k → iteratedFDeriv ℝ k χ x = 0)
    (hZ : ∀ x ∈ Z, ∀ k ≤ 5, ‖iteratedFDeriv ℝ k w x‖ * ι ^ (6 - k) ≤ M)
    (hc : 0 ≤ c) (hM : 0 ≤ M) (hA0 : 0 ≤ A) :
    ∀ k ≤ 6, ∀ x, ‖iteratedFDeriv ℝ k (fun x => χ x * w x) x‖ ≤ 64 * (c * (A + M)) := by
  intro k hk x
  have hχ6 : ContDiff ℝ 6 χ := hχ.1.of_le (by simp)
  refine (norm_iteratedFDeriv_mul_le hχ6 hw x (by exact_mod_cast hk)).trans ?_
  have hι0 : 0 ≤ ι := by linarith
  have hterm : ∀ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i χ x‖ *
      ‖iteratedFDeriv ℝ (k - i) w x‖ ≤ (k.choose i : ℝ) * (c * (A + M)) := by
    intro i hi
    have hi' : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hch : (0 : ℝ) ≤ k.choose i := by positivity
    suffices h : ‖iteratedFDeriv ℝ i χ x‖ * ‖iteratedFDeriv ℝ (k - i) w x‖ ≤ c * (A + M) by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h hch
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · have h1 := hχ.2 0 (by norm_num) x
      rw [pow_zero, mul_one] at h1
      have h2 := hA (k - 0) (by omega) x
      calc _ ≤ c * A := mul_le_mul h1 h2 (norm_nonneg _) hc
        _ ≤ c * (A + M) := mul_le_mul_of_nonneg_left (by linarith) hc
    by_cases hx : x ∈ Z
    · have h1 := hχ.2 i (hi'.trans hk) x
      have h2 := hZ x hx (k - i) (by omega)
      have hpow : ι ^ i ≤ ι ^ (6 - (k - i)) := pow_le_pow_right₀ hι (by omega)
      have h3 : ι ^ i * ‖iteratedFDeriv ℝ (k - i) w x‖ ≤ M :=
        (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans (by rw [mul_comm]; exact h2)
      calc ‖iteratedFDeriv ℝ i χ x‖ * ‖iteratedFDeriv ℝ (k - i) w x‖
          ≤ c * ι ^ i * ‖iteratedFDeriv ℝ (k - i) w x‖ :=
            mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ = c * (ι ^ i * ‖iteratedFDeriv ℝ (k - i) w x‖) := by ring
        _ ≤ c * M := mul_le_mul_of_nonneg_left h3 hc
        _ ≤ c * (A + M) := mul_le_mul_of_nonneg_left (by linarith) hc
    · rw [hloc x hx i hi0, norm_zero, zero_mul]; positivity
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul]
  have hs : ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) = 2 ^ k := by
    exact_mod_cast Nat.sum_range_choose k
  rw [hs]
  have h2 : (2 : ℝ) ^ k ≤ 2 ^ 6 := pow_le_pow_right₀ (by norm_num) hk
  have h0 : 0 ≤ c * (A + M) := by positivity
  nlinarith

/-- The two-sided edge `t ↦ s((c - t)/η) s((c + t)/η)` in coordinate `j`. -/
noncomputable def slabCut (c η : ℝ) (j : Fin 3) (x : R3) : ℝ :=
  Real.smoothTransition (c / η + (-(1 / η)) * x j) *
    Real.smoothTransition (c / η + (1 / η) * x j)

/-- **The boundary-fixing cutoff**: `1` where every `|x_j| ≤ c - η`, `0` where some `|x_j| ≥ c`. -/
noncomputable def fixCut (c η : ℝ) (x : R3) : ℝ := slabCut c η 0 x * slabCut c η 1 x * slabCut c η 2 x

theorem exists_sSmall_fixCut :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c η : ℝ, 0 < η → SSmall 6 C (1 / η) (fixCut c η) := by
  obtain ⟨S, hS1, hS⟩ := exists_bound_smoothTransition 6
  have hS0 : 0 ≤ S := by linarith
  refine ⟨2 ^ 6 * (2 ^ 6 * (2 ^ 6 * (S * S) * (2 ^ 6 * (S * S))) * (2 ^ 6 * (S * S))),
    by positivity, fun c η hη => ?_⟩
  have hι : 0 ≤ 1 / η := by positivity
  have hb1 : |(-(1 / η))| ≤ 1 / η := by rw [abs_neg, abs_of_nonneg hι]
  have hb2 : |1 / η| ≤ 1 / η := (abs_of_nonneg hι).le
  have hslab : ∀ j, SSmall 6 (2 ^ 6 * (S * S)) (1 / η) (slabCut c η j) := fun j =>
    (sSmall_factor hS (c / η) _ _ hb1 j).mul (sSmall_factor hS (c / η) _ _ hb2 j) hS0 hS0 hι
  have h2 := (hslab 0).mul (hslab 1) (by positivity) (by positivity) hι
  exact h2.mul (hslab 2) (by positivity) (by positivity) hι

theorem slabCut_eq_one {c η : ℝ} (hη : 0 < η) {x : R3} {j : Fin 3} (hx : |x j| ≤ c - η) :
    slabCut c η j x = 1 := by
  have h := abs_le.1 (hx.trans le_rfl)
  unfold slabCut
  rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, mul_one]
  · rw [show c / η + 1 / η * x j = (c + x j) / η by ring, le_div_iff₀ hη]
    linarith [(abs_le.1 hx).1]
  · rw [show c / η + -(1 / η) * x j = (c - x j) / η by ring, le_div_iff₀ hη]
    linarith [(abs_le.1 hx).2]

theorem slabCut_eq_zero {c η : ℝ} (hη : 0 < η) {x : R3} {j : Fin 3} (hx : c ≤ |x j|) :
    slabCut c η j x = 0 := by
  unfold slabCut
  rcases le_abs'.1 hx with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (x := c / η + 1 / η * x j), mul_zero]
    rw [show c / η + 1 / η * x j = (c + x j) / η by ring]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le
  · rw [Real.smoothTransition.zero_of_nonpos (x := c / η + -(1 / η) * x j), zero_mul]
    rw [show c / η + -(1 / η) * x j = (c - x j) / η by ring]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le

theorem fixCut_eq_one {c η : ℝ} (hη : 0 < η) {x : R3} (hx : ∀ j, |x j| ≤ c - η) :
    fixCut c η x = 1 := by
  simp [fixCut, slabCut_eq_one hη (hx _)]

theorem fixCut_eq_zero {c η : ℝ} (hη : 0 < η) {x : R3} (hx : ∃ j, c ≤ |x j|) :
    fixCut c η x = 0 := by
  obtain ⟨j, hj⟩ := hx
  have h := slabCut_eq_zero hη hj
  unfold fixCut
  fin_cases j <;> simp_all

theorem isOpen_lt_all (a : ℝ) : IsOpen {x : R3 | ∀ j : Fin 3, |x j| < a} := by
  have : {x : R3 | ∀ j : Fin 3, |x j| < a} = ⋂ j : Fin 3, {x : R3 | |x j| < a} := by
    ext x; simp
  rw [this]
  exact isOpen_iInter_of_finite fun j =>
    isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) j : R3 →L[ℝ] ℝ).continuous.abs continuous_const

theorem isOpen_gt_some (a : ℝ) : IsOpen {x : R3 | ∃ j : Fin 3, a < |x j|} := by
  have : {x : R3 | ∃ j : Fin 3, a < |x j|} = ⋃ j : Fin 3, {x : R3 | a < |x j|} := by
    ext x; simp
  rw [this]
  exact isOpen_iUnion fun j =>
    isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) j : R3 →L[ℝ] ℝ).continuous.abs

/-- Off the transition collar the cutoff is locally constant, so its derivatives vanish. -/
theorem iteratedFDeriv_fixCut_eq_zero {c η : ℝ} (hη : 0 < η) {x : R3}
    (hx : ¬ ((∃ j, c - η ≤ |x j|) ∧ ∀ j, |x j| ≤ c)) {k : ℕ} (hk : 1 ≤ k) :
    iteratedFDeriv ℝ k (fixCut c η) x = 0 := by
  rw [not_and_or] at hx
  rcases hx with h | h
  · push Not at h
    have hev : fixCut c η =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
      Filter.eventually_of_mem ((isOpen_lt_all (c - η)).mem_nhds h) fun y hy =>
        fixCut_eq_one hη fun j => (hy j).le
    rw [(EventuallyEq.iteratedFDeriv ℝ hev k).eq_of_nhds, iteratedFDeriv_const_of_ne (by omega)]
    rfl
  · push Not at h
    have hev : fixCut c η =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem ((isOpen_gt_some c).mem_nhds h) fun y hy => by
        obtain ⟨j, hj⟩ := hy
        exact fixCut_eq_zero hη ⟨j, hj.le⟩
    rw [(EventuallyEq.iteratedFDeriv ℝ hev k).eq_of_nhds, iteratedFDeriv_const_of_ne (by omega)]
    rfl

end Cutoff

/-! ### The source divergence vanishes where the cutoff is `1` -/

section Inner

variable {L : ℝ} (hL : 0 < L) {P : R3 → Matrix (Fin 3) (Fin 3) ℝ}
  (hPc : ∀ i j, Continuous fun x => (1 + P x) i j)
  (hE : IsAnisoElliptic (1 / 2) 2 fun x => 1 + P x)

/-- **Weak `(1+P)`-harmonicity of `F_j` where the cutoff is `1`** (any cutoff `χ`, any open
`U ⊆ Q_{L+3/4}` on which `χ = 1`). Same proof as `weak_colMat_inner`. -/
theorem weak_colMat_of_cut {L' : ℝ} (D : CubeDiffeo L') {χ : R3 → ℝ} (hχ2 : ContDiff ℝ 2 χ)
    {U : Set R3} (hU : IsOpen U) (hUs : U ⊆ boxSetND b3 (L + 3 / 4)) (hχ1 : ∀ x ∈ U, χ x = 1)
    {w : Fin 3 → R3 → ℝ} (hw2 : ∀ l, ContDiff ℝ 2 (w l))
    (hF : D.F = fun x => x + vecOf (fun l y => χ y * w l y) x) (j : Fin 3)
    (hwa : ∀ᵐ x ∂(volume.restrict (boxSetND b3 (L + 3 / 4))),
      ((dirCorr hL hPc hE j : H1Box3 (L + 1)).1 x : EuclideanSpace ℝ (Fin 4)) = jet4 (w j) x)
    (φ : R3 → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ U) (hA1 : ∀ i k, ContDiff ℝ 1 fun x => (1 + P x) i k) :
    ∑ i, ∫ x, colMat D (A := fun x => 1 + P x) j x i j * gradVec φ x i = 0 := by
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  have hvd : ∀ l, Differentiable ℝ fun y => χ y * w l y := fun l =>
    (hχ2.mul (hw2 l)).differentiable (by norm_num)
  have hev : ∀ x ∈ U, ∀ f : R3 → ℝ, (fun y => χ y * f y) =ᶠ[𝓝 x] f := fun x hx f => by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [hχ1 y hy, one_mul]
  have hjac : ∀ x ∈ U, ∀ k, D.jac x j k =
      (if j = k then 1 else 0) + gradVec (w j) x k := fun x hx k => by
    rw [jac_eq D hvd hF x, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply,
      (hev x hx (w j)).fderiv_eq]
    rfl
  set dens : R3 → ℝ := fun x => ∑ i, gradVec φ x i *
    ∑ k, (1 + P x) i k * ((if j = k then 1 else 0) + gradVec (w j) x k) with hdens
  have hpt : ∀ x, ∑ i, colMat D (A := fun x => 1 + P x) j x i j * gradVec φ x i = dens x := by
    intro x
    by_cases hx : x ∈ tsupport φ
    · simp only [hdens, colMat, Matrix.of_apply, hjac x (hφs hx)]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    · simp [hdens, gradVec_eq_zero_of_notMem_tsupport hx]
  have hq := contDiff_colMat D hA1 j
  have hφd : ∀ i, Continuous fun x => gradVec φ x i :=
    continuous_gradVec_coord_h1 (hφ.of_le (by simp))
  have i1 : ∀ i, Integrable fun x => colMat D (A := fun x => 1 + P x) j x i j * gradVec φ x i :=
    fun i => ((hq i j).continuous.mul (hφd i)).integrable_of_hasCompactSupport
      (hφc.fderiv_apply (𝕜 := ℝ) _).mul_left
  rw [← integral_finsetSum _ fun i _ => i1 i]
  simp only [hpt]
  have hsub1 : boxSetND b3 (L + 3 / 4) ⊆ boxSetND b3 (L + 1) := boxSetND_mono (by linarith)
  set e := embH1 (L + 1) (pos_succ hL) φ (hφ2.of_le (by norm_num))
  have he : e ∈ H10Box3 (L + 1) (pos_succ hL) :=
    embH1_mem_H10Box3 (pos_succ hL) hφ2 (vanishes_of_tsupport (hφs.trans hUs))
  have hje : ∀ᵐ x ∂(μBox3 (L + 1)), (e.1 x : EuclideanSpace ℝ (Fin 4)) = jet4 φ x :=
    (memLp_two_μBox3_of_continuous (L + 1) (continuous_jet4 (hφ2.of_le (by norm_num)))).coeFn_toLp
  set c := embH1 (L + 1) (pos_succ hL) (coordFn j) (contDiff_coordFn j)
  have hjc : ∀ᵐ x ∂(μBox3 (L + 1)), (c.1 x : EuclideanSpace ℝ (Fin 4)) = jet4 (coordFn j) x :=
    (memLp_two_μBox3_of_continuous (L + 1) (continuous_jet4 (contDiff_coordFn j))).coeFn_toLp
  have hYeq : dirCoord hL hPc hE j = dirCorr hL hPc hE j + c := (sub_add_cancel _ _).symm
  have hY : ∀ᵐ x ∂(μBox3 (L + 1)), ((dirCoord hL hPc hE j : H1Box3 (L + 1)).1 x :
      EuclideanSpace ℝ (Fin 4)) = (dirCorr hL hPc hE j : H1Box3 (L + 1)).1 x + c.1 x := by
    rw [hYeq]
    exact Lp.coeFn_add _ _
  have hw' : ∀ᵐ x ∂(μBox3 (L + 1)), x ∈ boxSetND b3 (L + 3 / 4) →
      ((dirCorr hL hPc hE j : H1Box3 (L + 1)).1 x : EuclideanSpace ℝ (Fin 4)) = jet4 (w j) x := by
    rw [← ae_restrict_iff' (measurableSet_boxSetND b3 _), restrict_μBox3 (by linarith)]
    exact hwa
  have h5 := dirCoord_harmonic hL hPc hE j e he
  rw [h1AnisoBilin_symm (fun x => (hE x).1), h1AnisoBilin_eq] at h5
  rw [← h5, ← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := boxSetND b3 (L + 1)) fun x hx => ?_]
  · refine integral_congr_ae ?_
    filter_upwards [hje, hjc, hY, hw'] with x hx1 hx2 hx3 hx4
    rw [hx3, hx1, hx2]
    by_cases hxs : x ∈ tsupport φ
    · rw [hx4 (hUs (hφs hxs))]
      simp only [hdens, bilinDensity, jet4, dotProduct, Matrix.mulVec, PiLp.add_apply,
        Fin.cases_succ, gradVec_coordFn]
      exact Finset.sum_congr rfl fun i _ => by
        congr 1
        exact Finset.sum_congr rfl fun k _ => by ring
    · rw [bilinDensity_of_grad_zero_left _ _ _ x fun i => by
        simp [jet4, gradVec_eq_zero_of_notMem_tsupport hxs]]
      simp [hdens, gradVec_eq_zero_of_notMem_tsupport hxs]
  · have hxs : x ∉ tsupport φ := fun h => hx (hsub1 (hUs (hφs h)))
    simp [hdens, gradVec_eq_zero_of_notMem_tsupport hxs]

/-- **The source divergence vanishes where the cutoff is `1`.** -/
theorem srcDiv_eq_zero_of_cut {L' : ℝ} (D : CubeDiffeo L') {χ : R3 → ℝ} (hχ2 : ContDiff ℝ 2 χ)
    {U : Set R3} (hU : IsOpen U) (hUs : U ⊆ boxSetND b3 (L + 3 / 4)) (hχ1 : ∀ x ∈ U, χ x = 1)
    {w : Fin 3 → R3 → ℝ} (hw2 : ∀ l, ContDiff ℝ 2 (w l))
    (hF : D.F = fun x => x + vecOf (fun l y => χ y * w l y) x) (j : Fin 3)
    (hwa : ∀ᵐ x ∂(volume.restrict (boxSetND b3 (L + 3 / 4))),
      ((dirCorr hL hPc hE j : H1Box3 (L + 1)).1 x : EuclideanSpace ℝ (Fin 4)) = jet4 (w j) x)
    (hA1 : ∀ i k, ContDiff ℝ 1 fun x => (1 + P x) i k) :
    ∀ x ∈ U, srcDiv D (A := fun x => 1 + P x) j x = 0 :=
  divCol_eq_zero_on' (contDiff_colMat D hA1 j) j hU
    fun φ hφ hφc hφs => weak_colMat_of_cut hL hPc hE D hχ2 hU hUs hχ1 hw2 hF j hwa φ hφ hφc hφs hA1

end Inner

/-! ### A pointwise bound for the source divergence -/

section Pointwise

/-- **Pointwise bound for the source divergence of `id + v`**:
`|div((1 + P) ∇F_j)| ≤ 9 ((1 + a₀) ‖D²v_j‖ + a₁ (1 + ‖Dv_j‖))` with `|P| ≤ a₀`, `‖DP‖ ≤ a₁`. -/
theorem abs_srcDiv_le_gen {L' : ℝ} (D : CubeDiffeo L') {v : Fin 3 → R3 → ℝ}
    (hv2 : ∀ l, ContDiff ℝ 2 (v l)) (hF : D.F = fun x => x + vecOf v x)
    {P : R3 → Matrix (Fin 3) (Fin 3) ℝ} (hP1 : ∀ i k, ContDiff ℝ 1 fun x => P x i k) (j : Fin 3)
    (x : R3) {a0 a1 b1 b2 : ℝ} (ha0 : ∀ i k, |P x i k| ≤ a0)
    (ha1 : ∀ i k, ‖fderiv ℝ (fun y => P y i k) x‖ ≤ a1) (hb1 : ‖fderiv ℝ (v j) x‖ ≤ b1)
    (hb2 : ‖iteratedFDeriv ℝ 2 (v j) x‖ ≤ b2) :
    |srcDiv D (A := fun x => 1 + P x) j x| ≤ 9 * ((1 + a0) * b2 + a1 * (1 + b1)) := by
  have hvd : ∀ l, Differentiable ℝ (v l) := fun l => (hv2 l).differentiable (by norm_num)
  have hd2 : Differentiable ℝ (fderiv ℝ (v j)) :=
    ((hv2 j).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hPd : ∀ i k, Differentiable ℝ fun y => P y i k := fun i k =>
    (hP1 i k).differentiable (by norm_num)
  -- the column field, entry by entry
  have hcol : ∀ i, (fun y => colMat D (A := fun x => 1 + P x) j y i j) = fun y =>
      ∑ k, ((1 : Matrix (Fin 3) (Fin 3) ℝ) i k + P y i k) *
        ((1 : Matrix (Fin 3) (Fin 3) ℝ) j k + fderiv ℝ (v j) y (𝐞 k)) := fun i => by
    funext y
    simp only [colMat, Matrix.of_apply, jac_eq D hvd hF y, Matrix.add_apply]
  set G : Fin 3 → R3 →L[ℝ] ℝ := fun k => fderiv ℝ (fun y => fderiv ℝ (v j) y (𝐞 k)) x
  have hG : ∀ k, HasFDerivAt (fun y => fderiv ℝ (v j) y (𝐞 k)) (G k) x := fun k =>
    ((hd2 x).hasFDerivAt.clm_apply (hasFDerivAt_const (𝐞 k) x)).differentiableAt.hasFDerivAt
  have hGi : ∀ i k, |G k (𝐞 i)| ≤ b2 := fun i k => by
    have h := (hd2 x).hasFDerivAt.clm_apply (hasFDerivAt_const (𝐞 k) x)
    have he : G k (𝐞 i) = iteratedFDeriv ℝ 2 (v j) x ![𝐞 i, 𝐞 k] := by
      simp only [G]
      rw [h.fderiv, iteratedFDeriv_two_apply]
      simp
    rw [he, ← Real.norm_eq_abs]
    refine ((iteratedFDeriv ℝ 2 (v j) x).le_opNorm _).trans ?_
    simpa [Fin.prod_univ_two, norm_single_eq_one] using hb2
  have hterm : ∀ i k, HasFDerivAt (fun y => ((1 : Matrix (Fin 3) (Fin 3) ℝ) i k + P y i k) *
      ((1 : Matrix (Fin 3) (Fin 3) ℝ) j k + fderiv ℝ (v j) y (𝐞 k)))
      (((1 : Matrix (Fin 3) (Fin 3) ℝ) i k + P x i k) • G k +
        ((1 : Matrix (Fin 3) (Fin 3) ℝ) j k + fderiv ℝ (v j) x (𝐞 k)) •
          fderiv ℝ (fun y => P y i k) x) x := fun i k => by
    have h1 := ((hPd i k) x).hasFDerivAt.const_add ((1 : Matrix (Fin 3) (Fin 3) ℝ) i k)
    have h2 := (hG k).const_add ((1 : Matrix (Fin 3) (Fin 3) ℝ) j k)
    convert h1.mul h2 using 1
  have hgrad : ∀ i, gradVec (fun y => colMat D (A := fun x => 1 + P x) j y i j) x i =
      ∑ k, (((1 : Matrix (Fin 3) (Fin 3) ℝ) i k + P x i k) * G k (𝐞 i) +
        ((1 : Matrix (Fin 3) (Fin 3) ℝ) j k + fderiv ℝ (v j) x (𝐞 k)) *
          fderiv ℝ (fun y => P y i k) x (𝐞 i)) := fun i => by
    rw [gradVec, hcol i, (HasFDerivAt.fun_sum (u := Finset.univ) fun k _ => hterm i k).fderiv]
    simp
  have hone : ∀ i k, |(1 : Matrix (Fin 3) (Fin 3) ℝ) i k| ≤ 1 := fun i k => by
    rw [Matrix.one_apply]; split_ifs <;> simp
  have hbd : ∀ i k, |(((1 : Matrix (Fin 3) (Fin 3) ℝ) i k + P x i k) * G k (𝐞 i) +
        ((1 : Matrix (Fin 3) (Fin 3) ℝ) j k + fderiv ℝ (v j) x (𝐞 k)) *
          fderiv ℝ (fun y => P y i k) x (𝐞 i))| ≤ (1 + a0) * b2 + a1 * (1 + b1) := by
    intro i k
    have e1 : |(1 : Matrix (Fin 3) (Fin 3) ℝ) i k + P x i k| ≤ 1 + a0 :=
      (abs_add_le _ _).trans (add_le_add (hone i k) (ha0 i k))
    have e2 : |(1 : Matrix (Fin 3) (Fin 3) ℝ) j k + fderiv ℝ (v j) x (𝐞 k)| ≤ 1 + b1 := by
      refine (abs_add_le _ _).trans (add_le_add (hone j k) ?_)
      rw [← Real.norm_eq_abs]
      exact ((fderiv ℝ (v j) x).le_opNorm _).trans (by rw [norm_single_eq_one, mul_one]; exact hb1)
    have e3 : |fderiv ℝ (fun y => P y i k) x (𝐞 i)| ≤ a1 := by
      rw [← Real.norm_eq_abs]
      exact ((fderiv ℝ (fun y => P y i k) x).le_opNorm _).trans
        (by rw [norm_single_eq_one, mul_one]; exact ha1 i k)
    have hb20 : 0 ≤ b2 := (abs_nonneg _).trans (hGi i k)
    have ha10 : 0 ≤ a1 := (abs_nonneg _).trans e3
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have := mul_le_mul e1 (hGi i k) (abs_nonneg _) ((abs_nonneg _).trans e1)
    have := mul_le_mul e2 e3 (abs_nonneg _) ((abs_nonneg _).trans e2)
    nlinarith
  unfold srcDiv divCol
  simp only [hgrad]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => hbd i k).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num
  linarith

end Pointwise

/-! ### The volume of the transition collar -/

section Volume

theorem volume_real_cube_pi (s : Set ℝ) (hs : MeasurableSet s) :
    volume.real {x : R3 | ∀ j : Fin 3, x j ∈ s} = (volume.real s) ^ 3 := by
  have hpre : {x : R3 | ∀ j : Fin 3, x j ∈ s} = (WithLp.ofLp) ⁻¹' (Set.univ.pi fun _ => s) := by
    ext x; simp
  rw [hpre, measureReal_def, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
    (MeasurableSet.univ_pi fun _ => hs).nullMeasurableSet, volume_pi_pi, Fin.prod_univ_three,
    ENNReal.toReal_mul, ENNReal.toReal_mul, measureReal_def]
  ring

/-- `|Q̄_L ∖ Q_{L-4η}| ≤ 12 L² η` for `0 ≤ 4η ≤ L`. -/
theorem volume_real_collar_le {L η : ℝ} (hη : 0 ≤ η) (hηL : 4 * η ≤ L) :
    volume.real {x : R3 | (∃ j, L / 2 - 2 * η ≤ |x j|) ∧ ∀ j, |x j| ≤ L / 2} ≤
      12 * L ^ 2 * η := by
  set a := L / 2 - 2 * η
  have ha : 0 ≤ a := by simp only [a]; linarith
  have haL : a ≤ L / 2 := by simp only [a]; linarith
  set Sc := {x : R3 | ∀ j : Fin 3, x j ∈ Icc (-(L / 2)) (L / 2)}
  set So := {x : R3 | ∀ j : Fin 3, x j ∈ Ioo (-a) a}
  have heq : {x : R3 | (∃ j, a ≤ |x j|) ∧ ∀ j, |x j| ≤ L / 2} = Sc \ So := by
    ext x
    simp only [Sc, So, mem_ofPred_eq, Set.mem_sdiff, mem_Icc, mem_Ioo, not_forall, ← abs_le,
      ← abs_lt, not_lt]
    tauto
  have hsub : So ⊆ Sc := fun x hx j => by
    have h := hx j
    simp only [mem_Ioo] at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hSo : MeasurableSet So := by
    have : So = (WithLp.ofLp) ⁻¹' (Set.univ.pi fun _ => Ioo (-a) a) := by ext x; simp [So]
    rw [this]
    exact (MeasurableSet.univ_pi fun _ => measurableSet_Ioo).preimage (by fun_prop)
  have hfin : volume Sc ≠ ⊤ := by
    have : Sc = (WithLp.ofLp) ⁻¹' (Set.univ.pi fun _ => Icc (-(L / 2)) (L / 2)) := by
      ext x; simp only [Sc, mem_ofPred_eq, mem_preimage, mem_univ_pi]
    rw [this, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
      (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
    exact ENNReal.prod_ne_top fun _ _ => by simp
  rw [heq, measureReal_sdiff hsub hSo hfin, volume_real_cube_pi _ measurableSet_Icc,
    volume_real_cube_pi _ measurableSet_Ioo, Real.volume_real_Icc, Real.volume_real_Ioo,
    max_eq_left (by linarith), max_eq_left (by linarith)]
  simp only [a]
  nlinarith [sq_nonneg η, mul_nonneg hη (mul_nonneg hη (by linarith : (0 : ℝ) ≤ 3 * L - 4 * η))]

end Volume

/-! ### The clauses shared by every gauge that fixes `∂Q_L` -/

section Clauses

open MathlibExt.Analysis.Scattering.NearConstantStability3D (GaugeWithError)

variable {L : ℝ} (hL : 0 < L) {P : R3 → Matrix (Fin 3) (Fin 3) ℝ}
  (hPc : ∀ i j, Continuous fun x => (1 + P x) i j)
  (hE : IsAnisoElliptic (1 / 2) 2 fun x => 1 + P x)

/-- For a cube diffeomorphism that is the identity wherever some `|x_j| ≥ L/2` and whose
push-forward error is `C⁵`-small, every clause of the gauge input except the divergence follows
as in `gauge_with_error`; the divergence clause follows from an `L¹` bound `M` on the source
divergence. -/
theorem clauses_of_gauge (hP0 : ∀ x, x ∉ boxSetND b3 L → P x = 0) {ε : ℝ} (hε : 0 ≤ ε)
    (hgap : GapLe hL (by norm_num : (0 : ℝ) < 1 / 2) hPc oneMat_cont hE isAnisoElliptic_oneMat' ε)
    (D : CubeDiffeo (L + 1)) (hfix : ∀ x : R3, (∃ j, L / 2 ≤ |x j|) → D.F x = x)
    (hK : ∀ y ∈ D.K, ∀ i, |y i| ≤ L / 2) {a : ℝ}
    (hH5 : MSmall 5 a fun y => D.push (fun x => 1 + P x) y - 1) (ha : a ≤ 1 / 6)
    (hA1 : ∀ i k, ContDiff ℝ 1 fun x => (1 + P x) i k) {M : ℝ}
    (hM : ∀ k, ∫ x, |srcDiv D (A := fun x => 1 + P x) k x| ≤ M) :
    (∀ y, y ∉ boxSetND b3 (L + 1 / 2) → D.push (fun x => 1 + P x) y - 1 = 0) ∧
      (∀ y, (D.push (fun x => 1 + P x) y - 1).IsSymm) ∧
      (∀ (κ : R3) (k : Fin 3), ‖∑ i, (κ i : ℂ) *
        hatH (fun y => D.push (fun x => 1 + P x) y - 1) κ i k‖ ≤ ‖κ‖ * (L + 1) * M) ∧
      ∀ u v : H1Box3 (L + 1),
        (∀ e ∈ H10Box3 (L + 1) (pos_succ hL),
          h1AnisoBilin (L + 1) (fun x => 1 + (D.push (fun x => 1 + P x) x - 1)) u e = 0) →
        (∀ e ∈ H10Box3 (L + 1) (pos_succ hL), h1AnisoBilin (L + 1) (fun _ => 1) v e = 0) →
        |h1AnisoBilin (L + 1) (fun y => D.push (fun x => 1 + P x) y - 1) u v| ≤
          liftConst (L + 1) ^ 2 * ε * ‖u‖ * ‖v‖ := by
  set H : R3 → Matrix (Fin 3) (Fin 3) ℝ := fun y => D.push (fun x => 1 + P x) y - 1 with hHdef
  have hpush : ∀ y, D.push (fun x => 1 + P x) y = 1 + H y := fun y => by simp [hHdef]
  have hKset : ∀ y, y ∉ boxSetND b3 (L + 1 / 2) → y ∉ D.K := fun y hy hyK => by
    apply hy
    rw [mem_boxSetND_iff]
    intro i
    have h := abs_le.1 (hK y hyK i)
    constructor <;> linarith [h.1, h.2]
  have hH0 : ∀ y, y ∉ boxSetND b3 (L + 1 / 2) → H y = 0 := fun y hy => by
    simp only [hHdef]
    rw [D.push_of_not_mem _ (hKset y hy), hP0 y fun h => hy (boxSetND_mono (by linarith) h)]
    simp
  have hsymP : ∀ y, (D.push (fun x => 1 + P x) y).IsSymm := fun y => by
    rw [D.push_apply]; exact CubeDiffeo.isSymm_pushforwardMatAt (hE _).1
  have hsym : ∀ y, (H y).IsSymm := fun y => (hsymP y).sub Matrix.isSymm_one
  have hEP : IsAnisoElliptic (1 / 2) 2 (D.push fun x => 1 + P x) := by
    have h := isAnisoElliptic_one_add (H := H) (fun y => (hpush y) ▸ hsymP y)
      (fun y i k => ((hH5 i k).abs_le y).trans ha)
    have he : (D.push fun x => 1 + P x) = fun y => 1 + H y := funext hpush
    rw [he]; exact h
  have hgap' := gapLe_succ hL hPc hE hP0 hε hgap
  refine ⟨hH0, hsym, fun κ k => ?_, fun u v hu hv => ?_⟩
  · have hR : ∀ y, y ∉ Metric.closedBall (0 : R3) (L + 1) →
        D.push (fun x => 1 + P x) y - 1 = 0 :=
      fun y hy => hH0 y fun hb => hy (by
        rw [Metric.mem_closedBall, dist_zero_right]; exact norm_le_of_mem_boxSetND hL.le hb)
    exact norm_sum_hatH_push_le D hA1 (by linarith) hR k (hM k) κ
  · have hu' : ∀ e ∈ H10Box3 (L + 1) (pos_succ hL),
        h1AnisoBilin (L + 1) (D.push fun x => 1 + P x) u e = 0 := by
      have he : (D.push fun x => 1 + P x) = fun y => 1 + H y := funext hpush
      rw [he]; exact hu
    have hDfix : ∀ x : R3, (∃ j, (L + 1) / 2 ≤ |x j|) → D.F x = x := fun x ⟨j, hj⟩ =>
      hfix x ⟨j, by linarith⟩
    have hPA : ∀ i j, Continuous fun x => D.push (fun x => 1 + P x) x i j := fun i j =>
      (D.contDiff_push hA1 i j).continuous
    exact abs_bilin_push_sub_one_le (pos_succ hL) (by norm_num) D hDfix hPc hE hPA hEP
      isAnisoElliptic_oneMat' hgap' hu' hv

end Clauses

end MathlibExt.Analysis.Scattering.NearConstantGaugeFix3D
