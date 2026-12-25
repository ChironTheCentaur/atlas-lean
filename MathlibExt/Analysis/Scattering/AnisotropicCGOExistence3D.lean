/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.TwistedBoxFourier3D

/-!
# Exponential solutions for a conductivity close to the identity: existence

Let `b` be an orthonormal basis of `ℝ³`, `ζ = τ (b₀ + i b₁)` with `τ > 0` (so `ζ·ζ = 0`), and let
`H` be a measurable symmetric-or-not matrix field, `|H| ≤ δ` (Frobenius), vanishing off the ball
of radius `R`. Let `T` be the box of side `ℓ > 2R` aligned with `b` and `K = 1 + τℓ/π`. If
`K δ ≤ 1/4` there are `φ` and `G = ζφ + ∇φ` in `L²(T)` with

* `u = e^{ζ·x} (1 + φ)` a weak solution of `div ((1 + H) ∇u) = 0` in the open box, with
  `∇u = e^{ζ·x} (ζ + G)`;
* `‖G‖_{L²(T)} ≤ (4/3) K ‖Hζ‖_{L²}` and `‖φ‖_{L²(T)} ≤ τ⁻¹ ‖G‖_{L²(T)}`.

Unlike `NearConstantCorrector3D.solution_estimate`, which bounds a corrector that is already known
to exist and to be compactly supported, this builds the solution, for every `τ > 0`. The corrector
`φ` is not compactly supported; it is `e^{iπ b₀·x/ℓ}` times a periodic `H¹` function on `T`.

## Route

Expand in the half-shifted modes `e^{iκₙ·x}` of `TwistedBoxFourier3D`. With `zₙ = ζ + iκₙ` the
equation reads `(zₙ·zₙ) φ̂ₙ + zₙ·F̂ₙ = 0`, `F = H (ζ + G)`. For `aₙ = |zₙ| φ̂ₙ` this is a fixed point
problem in `ℓ²(ℤ³)`, and the symbol bound `|z|² ≤ K |z·z|` makes it a contraction with constant
`K δ ≤ 1/4`. The weak form on the open box follows from Parseval and integration by parts against
the exponentials; the constant part `ζ` of the flux drops out because `ζ·ζ = 0`.

## Main results

* `exists_cgo_aniso`: the statement above.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace ComplexConjugate

namespace MathlibExt.Analysis.Scattering.AnisotropicCGOExistence3D

open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.NearConstantCorrector3D
open MathlibExt.Analysis.Scattering.TwistedBoxFourier3D

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- `ℓ²(ℤ³)`. -/
local notation "L2Z" => lp (fun _ : Fin 3 → ℤ => ℂ) 2

/-- The standard basis vector. -/
local notation:max "𝐞(" i ")" => (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3))

/-! ### Weak forms on an open set -/

/-- `g = ∇w` weakly in `U`. -/
def IsWeakGradOn (U : Set R3) (w : R3 → ℂ) (g : Fin 3 → R3 → ℂ) : Prop :=
  ∀ χ : R3 → ℂ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ U → ∀ i,
    ∫ x, w x * fderiv ℝ χ x 𝐞(i) = -∫ x, g i x * χ x

/-- `div F = 0` weakly in `U`. -/
def IsWeakDivFreeOn (U : Set R3) (F : Fin 3 → R3 → ℂ) : Prop :=
  ∀ χ : R3 → ℂ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ U →
    ∑ i, ∫ x, F i x * fderiv ℝ χ x 𝐞(i) = 0

variable (b : OrthonormalBasis (Fin 3) ℝ R3)

/-- The open box of side `ℓ` aligned with `b`. -/
def openBox (ℓ : ℝ) : Set R3 := {x | ∀ j, |⟪b j, x⟫| < ℓ / 2}

theorem openBox_subset (ℓ : ℝ) : openBox b ℓ ⊆ boxSetND b ℓ := fun x hx j => by
  have := abs_lt.1 (hx j)
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem isOpen_openBox (ℓ : ℝ) : IsOpen (openBox b ℓ) := by
  have : openBox b ℓ = ⋂ j : Fin 3, (fun x : R3 => |⟪b j, x⟫|) ⁻¹' Set.Iio (ℓ / 2) := by
    ext x; simp [openBox]
  rw [this]
  exact isOpen_iInter_of_finite fun j => isOpen_Iio.preimage (by fun_prop)

/-! ### Algebra -/

theorem norm_dot_sq_le (z w : Fin 3 → ℂ) :
    ‖∑ i, z i * w i‖ ^ 2 ≤ (∑ i, ‖z i‖ ^ 2) * ∑ i, ‖w i‖ ^ 2 := by
  have h : ‖∑ i, z i * w i‖ ≤ ∑ i, ‖z i‖ * ‖w i‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_mul _ _).le)
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

theorem sum_norm_sq_matvec_le (M : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℂ) :
    ∑ i, ‖∑ j, (M i j : ℂ) * v j‖ ^ 2 ≤ frobSq M * ∑ j, ‖v j‖ ^ 2 := by
  rw [frobSq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have := norm_dot_sq_le (fun j => (M i j : ℂ)) v
  simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using this

theorem sum_sq_nullVec (τ : ℝ) : ∑ j, nullVec b τ j ^ 2 = 0 := by
  rw [nullVec, sum_sq_cvec, norm_smul, norm_smul, b.orthonormal.1 0, b.orthonormal.1 1,
    inner_smul_left, inner_smul_right, b.orthonormal.2 (by decide : (0 : Fin 3) ≠ 1)]
  simp

theorem abs_entry_le {M : Matrix (Fin 3) (Fin 3) ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (h : frobSq M ≤ δ ^ 2)
    (i j : Fin 3) : |M i j| ≤ δ := by
  have h1 : M i j ^ 2 ≤ frobSq M :=
    (Finset.single_le_sum (f := fun j => M i j ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, M i j ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) hδ two_ne_zero).1 (by rw [sq_abs]; linarith)

/-! ### `ℓ²` helpers -/

theorem memℓp_two_of_le {f : (Fin 3 → ℤ) → ℂ} {u : (Fin 3 → ℤ) → ℝ} (hu : Summable u)
    (h : ∀ n, ‖f n‖ ^ 2 ≤ u n) : Memℓp f 2 := by
  refine (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).2 ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  exact Summable.of_nonneg_of_le (fun n => by positivity) h hu

theorem hasSum_sq (a : L2Z) : HasSum (fun n => ‖a n‖ ^ 2) (‖a‖ ^ 2) := by
  have := lp.hasSum_norm (p := 2) (by norm_num) a
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using this

/-! ### The size of the symbol -/

/-- `|zₙ|`. -/
def nz (ℓ τ : ℝ) (n : Fin 3 → ℤ) : ℝ := √(∑ j, ‖modeVec b ℓ τ n j‖ ^ 2)

theorem nz_sq (ℓ τ : ℝ) (n : Fin 3 → ℤ) : nz b ℓ τ n ^ 2 = ∑ j, ‖modeVec b ℓ τ n j‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem tau_le_nz {ℓ τ : ℝ} (hτ : 0 ≤ τ) (n : Fin 3 → ℤ) : τ ≤ nz b ℓ τ n :=
  (Real.le_sqrt hτ (by positivity)).2 (sq_le_symbol b ℓ τ n)

theorem nz_pos {ℓ τ : ℝ} (hτ : 0 < τ) (n : Fin 3 → ℤ) : 0 < nz b ℓ τ n :=
  hτ.trans_le (tau_le_nz b hτ.le n)

theorem norm_le_nz (ℓ τ : ℝ) (n : Fin 3 → ℤ) (j : Fin 3) : ‖modeVec b ℓ τ n j‖ ≤ nz b ℓ τ n :=
  (Real.le_sqrt (norm_nonneg _) (by positivity)).2 (Finset.single_le_sum (f := fun j => ‖modeVec b ℓ τ n j‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j))

theorem norm_div_nz_le (ℓ τ : ℝ) (n : Fin 3 → ℤ) (j : Fin 3) :
    ‖modeVec b ℓ τ n j / (nz b ℓ τ n : ℂ)‖ ≤ 1 := by
  have h0 : 0 ≤ nz b ℓ τ n := Real.sqrt_nonneg _
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg h0]
  rcases h0.eq_or_lt with h | h
  · rw [← h, div_zero]; norm_num
  · exact div_le_one_of_le₀ (norm_le_nz b ℓ τ n j) h.le

/-- `‖−|z| (z·w) / ((z·z) c)‖² ≤ (K/c)² |w|²` from `|z|² ≤ K |z·z|`. -/
theorem norm_sq_quot_le {z w : Fin 3 → ℂ} {K c : ℝ} (hK : 0 ≤ K) (hc : 0 < c)
    (hsym : ∑ j, ‖z j‖ ^ 2 ≤ K * ‖∑ j, z j ^ 2‖) (hz : ∑ j, z j ^ 2 ≠ 0) :
    ‖-((√(∑ j, ‖z j‖ ^ 2) : ℝ) : ℂ) * (∑ i, z i * w i) / ((∑ j, z j ^ 2) * (c : ℂ))‖ ^ 2 ≤
      (K / c) ^ 2 * ∑ i, ‖w i‖ ^ 2 := by
  set N := ∑ j, ‖z j‖ ^ 2
  set P := ‖∑ j, z j ^ 2‖
  have hP : 0 < P := norm_pos_iff.2 hz
  have hN : 0 ≤ N := by positivity
  rw [norm_div, norm_mul, norm_mul, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_real, Real.norm_of_nonneg hc.le,
    div_pow, mul_pow, mul_pow, Real.sq_sqrt hN]
  have hD := norm_dot_sq_le z w
  set W := ∑ i, ‖w i‖ ^ 2
  have hW : 0 ≤ W := by positivity
  rw [div_le_iff₀ (by positivity)]
  calc N * ‖∑ i, z i * w i‖ ^ 2 ≤ N * (N * W) := by gcongr
    _ = N ^ 2 * W := by ring
    _ ≤ (K * P) ^ 2 * W := by gcongr
    _ = (K / c) ^ 2 * W * (P ^ 2 * c ^ 2) := by field_simp

/-! ### The box: integrability -/

theorem volume_box_lt_top {ℓ : ℝ} (hℓ : 0 < ℓ) : volume (boxSetND b ℓ) < (⊤ : ℝ≥0∞) := by
  have h := congrArg (fun m : Measure (UnitAddTorus (Fin 3)) => m univ) (map_boxToTorus b hℓ)
  simp only [Measure.map_apply (continuous_boxToTorus b ℓ).measurable MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter, Measure.smul_apply,
    smul_eq_mul] at h
  rw [h]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

theorem integrable_of_memLp_box {ℓ : ℝ} (hℓ : 0 < ℓ) {f : R3 → ℂ} (hf : MemLp f 2)
    (hfs : ∀ x, x ∉ boxSetND b ℓ → f x = 0) : Integrable f := by
  have : IsFiniteMeasure (volume.restrict (boxSetND b ℓ)) :=
    isFiniteMeasure_restrict.2 (volume_box_lt_top b hℓ).ne
  refine (integrableOn_iff_integrable_of_support_subset (s := boxSetND b ℓ)
    fun x hx => ?_).1 ((hf.restrict _).integrable (by norm_num))
  by_contra h; exact hx (hfs x h)

theorem memLp_mul_ew_kv {ℓ : ℝ} {f : R3 → ℂ} (hf : MemLp f 2) (n : Fin 3 → ℤ) :
    MemLp (fun x => f x * ew (kv b ℓ n) x) 2 :=
  hf.of_le (hf.aestronglyMeasurable.mul (continuous_ew _).aestronglyMeasurable)
    (Eventually.of_forall fun x => by rw [norm_mul, norm_ew_kv, mul_one])

/-- Parseval for norms in the half-shifted basis. -/
theorem hasSum_norm_tw {ℓ : ℝ} (hℓ : 0 < ℓ) {f : R3 → ℂ} (hf : MemLp f 2)
    (hfs : ∀ x, x ∉ boxSetND b ℓ → f x = 0) :
    HasSum (fun n => ‖∫ x, f x * ew (kv b ℓ n) x‖ ^ 2) (ℓ ^ 3 * ∫ x, ‖f x‖ ^ 2) := by
  have hhc : Continuous (half b ℓ) := by unfold half; fun_prop
  have hF : MemLp (fun x => f x * half b ℓ x) 2 :=
    hf.of_le (hf.aestronglyMeasurable.mul hhc.aestronglyMeasurable)
      (Eventually.of_forall fun x => by rw [norm_mul, norm_half, mul_one])
  have h := hasSum_box b hℓ hF (fun x hx => by simp [hfs x hx])
  simp only [norm_mul _ (half b ℓ _), norm_half, mul_one] at h
  convert h using 3 with n
  simp only [ew_kv, mul_assoc]

/-- The pairing `∫ f w = ℓ⁻³ Σₙ (∫ f e^{-iκₙ·x}) (∫ w e^{iκₙ·x})`. -/
theorem hasSum_pair {ℓ : ℝ} (hℓ : 0 < ℓ) {f w : R3 → ℂ} (hf : MemLp f 2) (hw : MemLp w 2)
    (hfs : ∀ x, x ∉ boxSetND b ℓ → f x = 0) (hws : ∀ x, x ∉ boxSetND b ℓ → w x = 0) :
    HasSum (fun n => (∫ x, f x * ew (kv b ℓ n) x) * ∫ x, w x * ew (-kv b ℓ n) x)
      (ℓ ^ 3 * ∫ x, f x * w x) := by
  have hw' : MemLp (fun x => conj (w x)) 2 := hw.star
  have h := hasSum_inner_tw b hℓ hw' hf (fun x hx => by simp [hws x hx]) hfs
  have hc : ∀ n, conj (∫ x, conj (w x) * ew (kv b ℓ n) x) = ∫ x, w x * ew (-kv b ℓ n) x :=
    fun n => by
      rw [← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [map_mul, Complex.conj_conj, ew_neg]
      congr 1
      have h1 := norm_ew_kv b ℓ n x
      have h2 : ew (kv b ℓ n) x * conj (ew (kv b ℓ n) x) = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]; norm_num
      exact (eq_inv_of_mul_eq_one_right h2)
  simp only [hc, Complex.conj_conj] at h
  convert h using 2 with n
  · ring
  · congr 1; funext x; ring

/-! ### Synthesis as a function of the coefficients -/

/-- A chosen `L²` function on the box with coefficients `ℓ³ c`. -/
def synth {ℓ : ℝ} (hℓ : 0 < ℓ) (c : L2Z) : R3 → ℂ := Classical.choose (exists_synth b hℓ c)

theorem synth_spec {ℓ : ℝ} (hℓ : 0 < ℓ) (c : L2Z) :
    MemLp (synth b hℓ c) 2 ∧ (∀ x, x ∉ boxSetND b ℓ → synth b hℓ c x = 0) ∧
      (∀ n, ∫ x, synth b hℓ c x * ew (kv b ℓ n) x = ℓ ^ 3 * c n) ∧
      ∫ x, ‖synth b hℓ c x‖ ^ 2 = ℓ ^ 3 * ‖c‖ ^ 2 :=
  Classical.choose_spec (exists_synth b hℓ c)

/-! ### Test functions -/

theorem test_eq_zero {χ : R3 → ℂ} {ℓ : ℝ} (hU : tsupport χ ⊆ openBox b ℓ) {x : R3}
    (hx : x ∉ boxSetND b ℓ) : χ x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hx (openBox_subset b ℓ (hU h))

theorem test_fderiv_eq_zero {χ : R3 → ℂ} {ℓ : ℝ} (hU : tsupport χ ⊆ openBox b ℓ) {x : R3}
    (hx : x ∉ boxSetND b ℓ) (v : R3) : fderiv ℝ χ x v = 0 := by
  have : fderiv ℝ χ x = 0 := Function.notMem_support.1 fun h =>
    hx (openBox_subset b ℓ (hU (support_fderiv_subset ℝ h)))
  rw [this, ContinuousLinearMap.zero_apply]

theorem memLp_mul_bounded {f w : R3 → ℂ} (hf : MemLp f 2) (hw : Continuous w)
    (hws : HasCompactSupport w) : MemLp (fun x => f x * w x) 2 := by
  obtain ⟨C, hC⟩ := hw.bounded_above_of_compact_support hws
  exact hf.of_le_mul (c := C) (hf.aestronglyMeasurable.mul hw.aestronglyMeasurable)
    (Eventually.of_forall fun x => by rw [norm_mul, mul_comm]; gcongr; exact hC x)

theorem integrable_mul_test {ℓ : ℝ} (hℓ : 0 < ℓ) {f w : R3 → ℂ} (hf : MemLp f 2)
    (hfs : ∀ x, x ∉ boxSetND b ℓ → f x = 0) (hw : Continuous w) (hws : HasCompactSupport w) :
    Integrable fun x => f x * w x :=
  integrable_of_memLp_box b hℓ (memLp_mul_bounded hf hw hws) fun x hx => by simp [hfs x hx]

theorem integrable_mul_ew {ℓ : ℝ} (hℓ : 0 < ℓ) {f : R3 → ℂ} (hf : MemLp f 2)
    (hfs : ∀ x, x ∉ boxSetND b ℓ → f x = 0) (n : Fin 3 → ℤ) :
    Integrable fun x => f x * ew (kv b ℓ n) x :=
  integrable_of_memLp_box b hℓ (memLp_mul_ew_kv b hf n) fun x hx => by simp [hfs x hx]

/-! ### The coefficients of the twisted gradient -/

/-- The coefficients `(zₙⱼ/|zₙ|) aₙ` of the twisted gradient `Gⱼ`. -/
def gseq (ℓ τ : ℝ) (a : L2Z) (j : Fin 3) : L2Z :=
  ⟨fun n => modeVec b ℓ τ n j / (nz b ℓ τ n : ℂ) * a n,
    memℓp_two_of_le (hasSum_sq a).summable fun n => by
      rw [norm_mul]
      have := norm_div_nz_le b ℓ τ n j
      calc (‖modeVec b ℓ τ n j / (nz b ℓ τ n : ℂ)‖ * ‖a n‖) ^ 2 ≤ (1 * ‖a n‖) ^ 2 := by gcongr
        _ = ‖a n‖ ^ 2 := by ring⟩

theorem gseq_apply (ℓ τ : ℝ) (a : L2Z) (j : Fin 3) (n : Fin 3 → ℤ) :
    gseq b ℓ τ a j n = modeVec b ℓ τ n j / (nz b ℓ τ n : ℂ) * a n := rfl

theorem sum_norm_sq_gseq {ℓ τ : ℝ} (hτ : 0 < τ) (a : L2Z) (n : Fin 3 → ℤ) :
    ∑ j, ‖gseq b ℓ τ a j n‖ ^ 2 = ‖a n‖ ^ 2 := by
  have h0 := nz_pos (ℓ := ℓ) b hτ n
  simp only [gseq_apply, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg h0.le,
    mul_pow, div_pow, ← Finset.sum_mul, ← Finset.sum_div, ← nz_sq]
  rw [div_self (pow_pos h0 2).ne', one_mul]

theorem hasSum_sum_gseq {ℓ τ : ℝ} (hτ : 0 < τ) (a : L2Z) :
    HasSum (fun n => ∑ j, ‖gseq b ℓ τ a j n‖ ^ 2) (‖a‖ ^ 2) := by
  simp only [sum_norm_sq_gseq b hτ]; exact hasSum_sq a

/-- The twisted gradient `Gⱼ` built from the coefficients `a`. -/
def gfun {ℓ : ℝ} (hℓ : 0 < ℓ) (τ : ℝ) (a : L2Z) (j : Fin 3) : R3 → ℂ :=
  synth b hℓ (gseq b ℓ τ a j)

/-- The flux perturbation `H (ζ + G)`. -/
def fluxH (H : R3 → Matrix (Fin 3) (Fin 3) ℝ) (ζ : Fin 3 → ℂ) (g : Fin 3 → R3 → ℂ) (i : Fin 3)
    (x : R3) : ℂ := ∑ j, (H x i j : ℂ) * (ζ j + g j x)

section Flux

variable {H : R3 → Matrix (Fin 3) (Fin 3) ℝ} {R δ : ℝ}
  (hHm : ∀ i j, Measurable fun x => H x i j)
  (hHs : ∀ x, x ∉ Metric.closedBall (0 : R3) R → H x = 0) (hHb : ∀ x, frobSq (H x) ≤ δ ^ 2)
  (hδ : 0 ≤ δ)
include hHm hHb hδ

theorem memLp_H_mul (i j : Fin 3) {g : R3 → ℂ} (hg : MemLp g 2) :
    MemLp (fun x => (H x i j : ℂ) * g x) 2 :=
  hg.of_le_mul (c := δ)
    ((Complex.measurable_ofReal.comp (hHm i j)).aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (Eventually.of_forall fun x => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      gcongr; exact abs_entry_le hδ (hHb x) i j)

include hHs in
theorem memLp_H_const (i j : Fin 3) (c : ℂ) : MemLp (fun x => (H x i j : ℂ) * c) 2 := by
  have h1 : MemLp ((Metric.closedBall (0 : R3) R).indicator fun _ => (1 : ℂ)) 2 :=
    memLp_indicator_const 2 measurableSet_closedBall.nullMeasurableSet 1
      (Or.inr measure_closedBall_lt_top.ne)
  refine h1.of_le_mul (c := δ * ‖c‖)
    ((Complex.measurable_ofReal.comp (hHm i j)).mul_const c).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Metric.closedBall (0 : R3) R
  · rw [Set.indicator_of_mem hx, norm_one, mul_one, norm_mul, Complex.norm_real,
      Real.norm_eq_abs]
    gcongr; exact abs_entry_le hδ (hHb x) i j
  · simp [hHs x hx]
    positivity

include hHs in
theorem memLp_fluxH (ζ : Fin 3 → ℂ) {g : Fin 3 → R3 → ℂ} (hg : ∀ j, MemLp (g j) 2) (i : Fin 3) :
    MemLp (fluxH H ζ g i) 2 := by
  unfold fluxH
  refine memLp_finsetSum _ fun j _ => ?_
  have e : (fun x => (H x i j : ℂ) * (ζ j + g j x)) =
      (fun x => (H x i j : ℂ) * ζ j) + fun x => (H x i j : ℂ) * g j x := by
    funext x; simp only [Pi.add_apply]; ring
  rw [e]
  exact (memLp_H_const hHm hHs hHb hδ i j _).add (memLp_H_mul hHm hHb hδ i j (hg j))

omit hHm hHb hδ in
include hHs in
theorem fluxH_eq_zero (ζ : Fin 3 → ℂ) (g : Fin 3 → R3 → ℂ) (i : Fin 3) {x : R3}
    (hx : x ∉ Metric.closedBall (0 : R3) R) : fluxH H ζ g i x = 0 := by
  simp [fluxH, hHs x hx]

omit hHm hHb hδ in
include hHs in
theorem fluxH_eq_zero_box {ℓ : ℝ} (hRℓ : 2 * R < ℓ) (ζ : Fin 3 → ℂ) (g : Fin 3 → R3 → ℂ)
    (i : Fin 3) {x : R3} (hx : x ∉ boxSetND b ℓ) : fluxH H ζ g i x = 0 :=
  fluxH_eq_zero hHs ζ g i fun h => hx (closedBall_subset_boxSetND hRℓ b h)

/-- `Σᵢ ∫ |Σⱼ Hᵢⱼ vⱼ|² ≤ δ² Σⱼ ∫ |vⱼ|²`. -/
theorem sum_integral_matvec_le {v : Fin 3 → R3 → ℂ} (hv : ∀ j, MemLp (v j) 2) :
    ∑ i, ∫ x, ‖∑ j, (H x i j : ℂ) * v j x‖ ^ 2 ≤ δ ^ 2 * ∑ j, ∫ x, ‖v j x‖ ^ 2 := by
  have hint : ∀ i, Integrable fun x => ‖∑ j, (H x i j : ℂ) * v j x‖ ^ 2 := fun i =>
    (memLp_finsetSum _ fun j _ => memLp_H_mul hHm hHb hδ i j (hv j)).integrable_norm_pow
      two_ne_zero
  have hintv : ∀ j, Integrable fun x => ‖v j x‖ ^ 2 := fun j =>
    (hv j).integrable_norm_pow two_ne_zero
  rw [← integral_finsetSum _ fun i _ => hint i, ← integral_finsetSum _ fun j _ => hintv j,
    ← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ fun i _ => hint i)
    ((integrable_finsetSum _ fun j _ => hintv j).const_mul _) fun x => ?_
  exact (sum_norm_sq_matvec_le (H x) fun j => v j x).trans
    (mul_le_mul_of_nonneg_right (hHb x) (by positivity))

end Flux

end MathlibExt.Analysis.Scattering.AnisotropicCGOExistence3D
