/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Multi-channel quantum coupled-channel scattering in `ℝ³`

Channels `i : ι` (a finite type) with thresholds `thr i`, total energy `E`, and a matrix
potential `V : ℝ³ → Matrix ι ι ℂ`. The coupled-channel Schrödinger system is
`(-Δ + thrᵢ - E) uᵢ + ∑ⱼ Vᵢⱼ uⱼ = 0`. Channel `i` is open when `thrᵢ < E`, with wavenumber
`kᵢ = √(E - thrᵢ)` (`chanK`).

## Main results

* Thresholds: `chanK_pos_iff` (`kᵢ > 0 ↔ thrᵢ < E`), `chanK_sq_sub_sq`
  (`kᵢ² - kⱼ² = thrⱼ - thrᵢ`), `openChannels_mono`, `closed_decay` (closed channels decay like
  `e^{-√(thrᵢ - E) r}`); free coupled plane waves `free_coupled_planeWave`, with the Laplacian
  taken along coordinate lines (`coordLap`, `coordLap_planeWave`).
* S-matrix: the Cayley transform `cayleyS K = (1 + iK)(1 - iK)⁻¹` of a Hermitian K-matrix is
  unitary (`cayleyS_mem_unitary`), symmetric when `K` is (`cayleyS_transpose`), and
  `S - 1 = 2iK(1 - iK)⁻¹` (`cayleyS_sub_one`); for non-Hermitian `K = i·1` it is not unitary
  (`cayleyS_I_smul_one`).
* Matrix Born amplitude `bornAmp`:
  `f^B_{ij}(θ', θ) = -(1/4π) ∫ e^{-i kᵢ ⟨θ', x⟩} Vᵢⱼ(x) e^{i kⱼ ⟨θ, x⟩} dx`,
  `bornAmp_eq_fourier` (`= -(1/4π) 𝓕Vᵢⱼ((kᵢθ' - kⱼθ)/2π)`, Mathlib's `e^{-2πi⟨x, ξ⟩}`
  convention), reciprocity for Hermitian `V` (`bornAmp_conj`), Lipschitz bound
  `norm_bornAmp_le`, and the far-field limit of the first-Born wave `tendsto_bornField`.
* Born K-matrix on open channels × finitely many directions (`bornK`) is Hermitian
  (`bornK_isHermitian`), so its Cayley transform `bornS` is unitary (`bornS_mem_unitary`).
* Recovery: `exists_unit_transfer` (every `p` with `|a - b| ≤ ‖p‖ ≤ a + b` is `aθ' - bθ`),
  `fourier_eq_bornAmp` (closed-form reconstruction), `fourier_eq_of_bornAmp_eq` and
  `norm_fourier_sub_le` (fixed-energy uniqueness and `4πε` stability on that annulus),
  `eq_of_bornAmp_eq_energies` (data at all energies `> E0` determine `Vᵢⱼ` exactly).
* `multiChannelQuantumCoupledChannel3D` collects these for a Hermitian, continuous, compactly
  supported `V`.

## Scope

All scattering statements are first-Born (linear in `V`). The unitary S-matrix is the Cayley
transform of the Born K-matrix (K-matrix unitarization), not the exact S-matrix of the coupled
system; existence of the exact Lippmann–Schwinger solution and the Green's function identity
`(Δ + k²) G = -δ` are not proved here.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.MultiChannelQuantumCoupledChannel3D

open MeasureTheory Complex Real FourierTransform Matrix
open scoped RealInnerProductSpace ComplexConjugate ComplexOrder

/-- Euclidean `ℝ³`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {ι : Type*}

/-- Channel wavenumber `kᵢ = √(E - thrᵢ)` (zero for closed channels). -/
def chanK (E : ℝ) (thr : ι → ℝ) (i : ι) : ℝ := Real.sqrt (E - thr i)

theorem chanK_pos_iff (E : ℝ) (thr : ι → ℝ) (i : ι) : 0 < chanK E thr i ↔ thr i < E := by
  simp [chanK, Real.sqrt_pos, sub_pos]

theorem chanK_sq {E : ℝ} {thr : ι → ℝ} {i : ι} (h : thr i ≤ E) : chanK E thr i ^ 2 = E - thr i :=
  Real.sq_sqrt (sub_nonneg.2 h)

theorem chanK_sq_sub_sq {E : ℝ} {thr : ι → ℝ} {i j : ι} (hi : thr i ≤ E) (hj : thr j ≤ E) :
    chanK E thr i ^ 2 - chanK E thr j ^ 2 = thr j - thr i := by
  rw [chanK_sq hi, chanK_sq hj]; ring

theorem openChannels_mono {E E' : ℝ} (h : E ≤ E') (thr : ι → ℝ) :
    {i | thr i < E} ⊆ {i | thr i < E'} := fun _ hi => lt_of_lt_of_le hi h

/-- Closed channel: decaying solution of `-u'' + (thr i - E) u = 0`. -/
theorem closed_decay {E : ℝ} {thr : ι → ℝ} {i : ι} (h : E ≤ thr i) (r : ℝ) :
    deriv (deriv fun s => Real.exp (-(Real.sqrt (thr i - E) * s))) r =
      (thr i - E) * Real.exp (-(Real.sqrt (thr i - E) * r)) := by
  set κ := Real.sqrt (thr i - E)
  have h1 : ∀ s, HasDerivAt (fun s => Real.exp (-(κ * s))) (-κ * Real.exp (-(κ * s))) s := by
    intro s
    have h0 : HasDerivAt (fun s => -(κ * s)) (-κ) s := by
      exact ((hasDerivAt_id' s).const_mul κ).neg.congr_deriv (by ring)
    convert h0.exp using 1; ring
  have hd : deriv (fun s => Real.exp (-(κ * s))) = fun s => -κ * Real.exp (-(κ * s)) :=
    funext fun s => (h1 s).deriv
  rw [hd]
  have h2 := ((h1 r).const_mul (-κ))
  rw [h2.deriv]
  have : κ ^ 2 = thr i - E := Real.sq_sqrt (sub_nonneg.2 h)
  rw [← this]; ring

/-- Derivative of the phase `s ↦ e^{i(c + s b)}`. -/
theorem hasDerivAt_expPhase (c b s : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (↑(c + s * b) * I))
      (↑b * I * Complex.exp (↑(c + s * b) * I)) s := by
  have h : HasDerivAt (fun s : ℝ => (↑(c + s * b) : ℂ) * I) (↑b * I) s := by
    have := (((hasDerivAt_id s).mul_const b).const_add c).ofReal_comp.mul_const I
    simpa using this
  convert h.cexp using 1; ring

theorem deriv2_expPhase (c b : ℝ) :
    deriv (deriv fun s : ℝ => Complex.exp (↑(c + s * b) * I)) 0 =
      -(↑b ^ 2) * Complex.exp (↑c * I) := by
  have hd : deriv (fun s : ℝ => Complex.exp (↑(c + s * b) * I)) =
      fun s => ↑b * I * Complex.exp (↑(c + s * b) * I) :=
    funext fun s => (hasDerivAt_expPhase c b s).deriv
  rw [hd, ((hasDerivAt_expPhase c b 0).const_mul (↑b * I)).deriv]
  simp only [zero_mul, add_zero]
  ring_nf; rw [I_sq]; ring

/-- Laplacian along the coordinate lines of `ℝ³`. -/
def coordLap (u : E3 → ℂ) (x : E3) : ℂ :=
  ∑ l : Fin 3, deriv (deriv fun s : ℝ => u (x + s • EuclideanSpace.single l 1)) 0

/-- Plane wave `e^{i k ⟨θ, x⟩}`. -/
def planeWave (k : ℝ) (θ : E3) (x : E3) : ℂ := Complex.exp (↑(k * ⟪θ, x⟫) * I)

theorem coordLap_planeWave (k : ℝ) (θ x : E3) :
    coordLap (planeWave k θ) x = -(↑(k ^ 2 * ‖θ‖ ^ 2)) * planeWave k θ x := by
  have hl : ∀ l : Fin 3, (fun s : ℝ => planeWave k θ (x + s • EuclideanSpace.single l 1)) =
      fun s => Complex.exp (↑(k * ⟪θ, x⟫ + s * (k * θ l)) * I) := by
    intro l; funext s
    simp only [planeWave, inner_add_right, inner_smul_right, EuclideanSpace.inner_single_right]
    simp; ring_nf
  simp only [coordLap, hl, deriv2_expPhase]
  rw [← Finset.sum_mul]
  simp only [planeWave]
  congr 1
  rw [EuclideanSpace.norm_sq_eq, Finset.sum_neg_distrib]
  push_cast
  rw [Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Real.norm_eq_abs, ← Complex.ofReal_pow (|_|), sq_abs]; push_cast; ring


section Cayley

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Cayley transform `S = (1 + iK)(1 - iK)⁻¹` of a K-matrix. -/
def cayleyS (K : Matrix n n ℂ) : Matrix n n ℂ := (1 + I • K) * (1 - I • K)⁻¹

omit [Fintype n] in
theorem conjTranspose_one_sub {K : Matrix n n ℂ} (hK : K.IsHermitian) :
    (1 - I • K)ᴴ = 1 + I • K := by
  rw [conjTranspose_sub, conjTranspose_one, conjTranspose_smul, hK.eq]
  simp [sub_eq_add_neg]

theorem mul_conjTranspose_one_sub {K : Matrix n n ℂ} (hK : K.IsHermitian) :
    (1 - I • K) * (1 + I • K) = 1 + Kᴴ * K := by
  rw [hK.eq, sub_mul, mul_add, mul_add, one_mul, mul_one, one_mul, smul_mul_smul_comm, I_mul_I,
    neg_one_smul]
  abel

theorem isUnit_one_sub {K : Matrix n n ℂ} (hK : K.IsHermitian) : IsUnit (1 - I • K) := by
  have hpd : (1 + Kᴴ * K).PosDef := Matrix.PosDef.one.add_posSemidef
    (Matrix.posSemidef_conjTranspose_mul_self K)
  have hdet : (1 + Kᴴ * K).det ≠ 0 := hpd.det_pos.ne'
  rw [← mul_conjTranspose_one_sub hK, det_mul] at hdet
  exact (isUnit_iff_isUnit_det _).2 (left_ne_zero_of_mul hdet).isUnit

theorem isUnit_one_add {K : Matrix n n ℂ} (hK : K.IsHermitian) : IsUnit (1 + I • K) := by
  have := (isUnit_one_sub hK).star
  rwa [star_eq_conjTranspose, conjTranspose_one_sub hK] at this

theorem commute_one_sub_one_add (K : Matrix n n ℂ) :
    (1 - I • K) * (1 + I • K) = (1 + I • K) * (1 - I • K) := by
  simp only [sub_mul, mul_add, add_mul, mul_sub, one_mul, mul_one]; abel

theorem nonsing_inv_mul_comm {A B : Matrix n n ℂ} (hA : IsUnit A.det) (h : A * B = B * A) :
    A⁻¹ * B = B * A⁻¹ := by
  calc A⁻¹ * B = A⁻¹ * (B * A) * A⁻¹ := by
        rw [mul_assoc, mul_assoc, mul_nonsing_inv _ hA, mul_one]
    _ = A⁻¹ * A * B * A⁻¹ := by rw [← h, mul_assoc A⁻¹ A]
    _ = B * A⁻¹ := by rw [nonsing_inv_mul _ hA, one_mul]

theorem cayleyS_mem_unitary {K : Matrix n n ℂ} (hK : K.IsHermitian) :
    cayleyS K ∈ unitaryGroup n ℂ := by
  rw [mem_unitaryGroup_iff]
  have hA := (isUnit_iff_isUnit_det _).1 (isUnit_one_sub hK)
  have hB := (isUnit_iff_isUnit_det _).1 (isUnit_one_add hK)
  have hci : (1 - I • K)⁻¹ * (1 + I • K)⁻¹ = (1 + I • K)⁻¹ * (1 - I • K)⁻¹ := by
    rw [← Matrix.mul_inv_rev, ← Matrix.mul_inv_rev, commute_one_sub_one_add]
  have hB' : (1 + I • K)ᴴ = 1 - I • K := by
    rw [← conjTranspose_one_sub hK, conjTranspose_conjTranspose]
  rw [cayleyS, star_mul, star_eq_conjTranspose, star_eq_conjTranspose,
    conjTranspose_nonsing_inv, conjTranspose_one_sub hK, hB', mul_assoc, ← mul_assoc (1 - I • K)⁻¹,
    hci, ← mul_assoc, ← mul_assoc, mul_nonsing_inv _ hB, one_mul, nonsing_inv_mul _ hA]

theorem cayleyS_transpose {K : Matrix n n ℂ} (hK : K.IsHermitian) (hs : Kᵀ = K) :
    (cayleyS K)ᵀ = cayleyS K := by
  have hA := (isUnit_iff_isUnit_det _).1 (isUnit_one_sub hK)
  rw [cayleyS, transpose_mul, transpose_nonsing_inv]
  simp only [transpose_sub, transpose_add, transpose_one, transpose_smul, hs]
  exact nonsing_inv_mul_comm hA (commute_one_sub_one_add K)

/-- `S - 1 = 2i K (1 - iK)⁻¹`: the K-matrix enters `S` at first order as `2iK`. -/
theorem cayleyS_sub_one {K : Matrix n n ℂ} (hK : K.IsHermitian) :
    cayleyS K - 1 = ((2 : ℂ) * I) • K * (1 - I • K)⁻¹ := by
  have hA := (isUnit_iff_isUnit_det _).1 (isUnit_one_sub hK)
  calc cayleyS K - 1 = (1 + I • K) * (1 - I • K)⁻¹ - (1 - I • K) * (1 - I • K)⁻¹ := by
        rw [cayleyS, mul_nonsing_inv _ hA]
    _ = ((1 + I • K) - (1 - I • K)) * (1 - I • K)⁻¹ := (sub_mul _ _ _).symm
    _ = ((2 : ℂ) * I) • K * (1 - I • K)⁻¹ := by
        congr 1; rw [mul_smul, two_smul]; abel

/-- A non-Hermitian K: `K = i·1` gives `S = 0`, not unitary. -/
theorem cayleyS_I_smul_one [Nonempty n] : cayleyS (I • (1 : Matrix n n ℂ)) ∉ unitaryGroup n ℂ := by
  have h0 : cayleyS (I • (1 : Matrix n n ℂ)) = 0 := by
    rw [cayleyS, smul_smul, I_mul_I]; simp
  rw [h0, mem_unitaryGroup_iff]; simp

end Cayley

section Born

variable {ι : Type*}

/-- Born phase `e^{-i k_i ⟨θ', x⟩} e^{i k_j ⟨θ, x⟩}`. -/
def bornPhase (k : ι → ℝ) (θ' θ : E3) (i j : ι) (x : E3) : ℂ :=
  Complex.exp (↑(k j * ⟪θ, x⟫ - k i * ⟪θ', x⟫) * I)

/-- Matrix first-Born amplitude from channel `j`, direction `θ` into channel `i`, direction `θ'`. -/
def bornAmp (V : E3 → Matrix ι ι ℂ) (k : ι → ℝ) (θ' θ : E3) (i j : ι) : ℂ :=
  -(1 / (4 * π)) * ∫ x, bornPhase k θ' θ i j x * V x i j

theorem norm_bornPhase (k : ι → ℝ) (θ' θ : E3) (i j : ι) (x : E3) :
    ‖bornPhase k θ' θ i j x‖ = 1 := norm_exp_ofReal_mul_I _

theorem continuous_bornPhase (k : ι → ℝ) (θ' θ : E3) (i j : ι) :
    Continuous (bornPhase k θ' θ i j) := by
  unfold bornPhase; fun_prop

theorem integrable_bornPhase_mul {f : E3 → ℂ} (hf : Integrable f) (k : ι → ℝ) (θ' θ : E3)
    (i j : ι) : Integrable fun x => bornPhase k θ' θ i j x * f x :=
  hf.bdd_mul (continuous_bornPhase k θ' θ i j).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => (norm_bornPhase k θ' θ i j x).le)

theorem bornAmp_eq_fourier (V : E3 → Matrix ι ι ℂ) (k : ι → ℝ) (θ' θ : E3) (i j : ι) :
    bornAmp V k θ' θ i j =
      -(1 / (4 * π)) * 𝓕 (fun x => V x i j) ((2 * π)⁻¹ • (k i • θ' - k j • θ)) := by
  rw [bornAmp, Real.fourier_eq']
  refine congrArg (fun z : ℂ => -(1 / (4 * (π : ℂ))) * z) (integral_congr_ae ?_)
  refine Filter.Eventually.of_forall fun x => ?_
  simp only [bornPhase, smul_eq_mul]
  congr 3
  rw [inner_smul_right, inner_sub_right, inner_smul_right, inner_smul_right, real_inner_comm θ',
    real_inner_comm θ]
  field_simp
  push_cast; ring

theorem bornAmp_conj (V : E3 → Matrix ι ι ℂ) (hV : ∀ x, (V x).IsHermitian) (k : ι → ℝ)
    (θ' θ : E3) (i j : ι) : conj (bornAmp V k θ θ' j i) = bornAmp V k θ' θ i j := by
  rw [bornAmp, bornAmp, map_mul, ← integral_conj]
  have hc : conj (-(1 / (4 * (π : ℂ)))) = -(1 / (4 * π)) := by
    simp [map_ofNat]
  rw [hc]
  refine congrArg (fun z : ℂ => -(1 / (4 * (π : ℂ))) * z) (integral_congr_ae ?_)
  refine Filter.Eventually.of_forall fun x => ?_
  have h := congrFun (congrFun (hV x).eq i) j
  rw [conjTranspose_apply] at h
  rw [Complex.star_def] at h
  change conj (bornPhase k θ θ' j i x * V x j i) = bornPhase k θ' θ i j x * V x i j
  rw [map_mul, h]
  congr 1
  simp only [bornPhase, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast; ring

theorem bornAmp_sub {V V' : E3 → Matrix ι ι ℂ} (k : ι → ℝ) (θ' θ : E3) (i j : ι)
    (hV : Integrable fun x => V x i j) (hV' : Integrable fun x => V' x i j) :
    bornAmp V k θ' θ i j - bornAmp V' k θ' θ i j = bornAmp (V - V') k θ' θ i j := by
  rw [bornAmp, bornAmp, bornAmp, ← mul_sub, ← integral_sub (integrable_bornPhase_mul hV _ _ _ _ _)
    (integrable_bornPhase_mul hV' _ _ _ _ _)]
  refine congrArg (fun z : ℂ => -(1 / (4 * (π : ℂ))) * z) (integral_congr_ae ?_)
  refine Filter.Eventually.of_forall fun x => ?_
  simp [mul_sub]

theorem norm_bornAmp_le (V : E3 → Matrix ι ι ℂ) (k : ι → ℝ) (θ' θ : E3) (i j : ι) :
    ‖bornAmp V k θ' θ i j‖ ≤ (1 / (4 * π)) * ∫ x, ‖V x i j‖ := by
  rw [bornAmp, norm_mul, norm_neg, norm_div, norm_one, Complex.norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg pi_pos.le]
  gcongr
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  congr 1; funext x
  rw [norm_mul, norm_bornPhase, one_mul]


theorem norm_smul_add_smul_sq {u v : E3} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0)
    (s t : ℝ) : ‖s • u + t • v‖ ^ 2 = s ^ 2 + t ^ 2 := by
  rw [norm_add_sq_real, inner_smul_left, inner_smul_right, huv, norm_smul, norm_smul, hu, hv]
  simp [sq_abs]

theorem exists_unit_orthogonal (u : E3) (hu : u ≠ 0) : ∃ v : E3, ‖v‖ = 1 ∧ ⟪u, v⟫ = 0 := by
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩
  have hr : Module.finrank ℝ (ℝ ∙ u)ᗮ = 2 := Submodule.finrank_orthogonal_span_singleton hu
  have hne : (ℝ ∙ u)ᗮ ≠ ⊥ := by
    intro h; rw [h, finrank_bot] at hr; exact absurd hr (by norm_num)
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hw
  refine ⟨‖w‖⁻¹ • w, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw0)]
  · rw [inner_smul_right, hw, mul_zero]

theorem norm_eq_one_of_sq {w : E3} (h : ‖w‖ ^ 2 = 1) : ‖w‖ = 1 := by
  rw [← one_pow 2] at h
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 h

/-- Every momentum transfer `p` in the closed annulus `|a - b| ≤ ‖p‖ ≤ a + b` is `a θ' - b θ` for
unit directions `θ', θ`. -/
theorem exists_unit_transfer {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (p : E3) (h1 : |a - b| ≤ ‖p‖)
    (h2 : ‖p‖ ≤ a + b) : ∃ θ' θ : E3, ‖θ'‖ = 1 ∧ ‖θ‖ = 1 ∧ a • θ' - b • θ = p := by
  by_cases hp : p = 0
  · subst hp
    have hab : a = b := by
      have := abs_nonneg (a - b); rw [norm_zero] at h1
      linarith [abs_eq_zero.1 (le_antisymm h1 this)]
    refine ⟨EuclideanSpace.single 0 1, EuclideanSpace.single 0 1, by simp, by simp, ?_⟩
    rw [hab, sub_self]
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = ‖p‖ := ⟨_, rfl⟩
  rw [← hρ] at h1 h2
  have hρ0 : 0 < ρ := hρ ▸ norm_pos_iff.2 hp
  obtain ⟨u, hu_def⟩ : ∃ u : E3, u = ρ⁻¹ • p := ⟨_, rfl⟩
  have hu : ‖u‖ = 1 := by
    rw [hu_def, norm_smul, norm_inv, Real.norm_of_nonneg hρ0.le, ← hρ]
    exact inv_mul_cancel₀ hρ0.ne'
  obtain ⟨v, hv, huv⟩ := exists_unit_orthogonal u (norm_ne_zero_iff.1 (by rw [hu]; norm_num))
  obtain ⟨α, hα_def⟩ : ∃ α, α = (ρ ^ 2 + a ^ 2 - b ^ 2) / (2 * a * ρ) := ⟨_, rfl⟩
  obtain ⟨γ, hγ_def⟩ : ∃ γ, γ = (a ^ 2 - b ^ 2 - ρ ^ 2) / (2 * b * ρ) := ⟨_, rfl⟩
  rw [abs_le] at h1
  have hα : α ^ 2 ≤ 1 := by
    rw [hα_def, div_pow, div_le_one (by positivity)]
    have key : (2 * a * ρ) ^ 2 - (ρ ^ 2 + a ^ 2 - b ^ 2) ^ 2 =
        (a + b - ρ) * (b + ρ - a) * (ρ + a - b) * (ρ + a + b) := by ring
    have : 0 ≤ (a + b - ρ) * (b + ρ - a) * (ρ + a - b) * (ρ + a + b) := by
      apply mul_nonneg (mul_nonneg (mul_nonneg _ _) _) _ <;> linarith
    linarith
  obtain ⟨β, hβ_def⟩ : ∃ β, β = Real.sqrt (1 - α ^ 2) := ⟨_, rfl⟩
  have hβ : β ^ 2 = 1 - α ^ 2 := hβ_def ▸ Real.sq_sqrt (by linarith)
  obtain ⟨δ, hδ_def⟩ : ∃ δ, δ = a * β / b := ⟨_, rfl⟩
  have hγδ : γ ^ 2 + δ ^ 2 = 1 := by
    have hδ2 : δ ^ 2 = a ^ 2 * (1 - α ^ 2) / b ^ 2 := by rw [hδ_def, div_pow, mul_pow, hβ]
    rw [hδ2, hγ_def, hα_def]
    field_simp
    ring
  refine ⟨α • u + β • v, γ • u + δ • v, ?_, ?_, ?_⟩
  · apply norm_eq_one_of_sq
    rw [norm_smul_add_smul_sq hu hv huv, hβ]; ring
  · apply norm_eq_one_of_sq
    rw [norm_smul_add_smul_sq hu hv huv, hγδ]
  · have e1 : a * α - b * γ = ρ := by
      rw [hα_def, hγ_def]; field_simp; ring
    have e2 : a * β - b * δ = 0 := by
      rw [hδ_def]; field_simp; ring
    calc a • (α • u + β • v) - b • (γ • u + δ • v) = (a * α - b * γ) • u + (a * β - b * δ) • v := by
          module
      _ = p := by
          rw [e1, e2, zero_smul, add_zero, hu_def, smul_smul, mul_inv_cancel₀ hρ0.ne', one_smul]


/-- Reconstruction formula: any pair of unit directions realizing the transfer `2πξ` reads off
`𝓕 V_ij (ξ)` from one Born datum. -/
theorem fourier_eq_bornAmp (V : E3 → Matrix ι ι ℂ) (k : ι → ℝ) {θ' θ : E3} (i j : ι) (ξ : E3)
    (h : k i • θ' - k j • θ = (2 * π) • ξ) :
    𝓕 (fun x => V x i j) ξ = -(4 * π) * bornAmp V k θ' θ i j := by
  rw [bornAmp_eq_fourier, h, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  have : (π : ℂ) ≠ 0 := by exact_mod_cast pi_pos.ne'
  field_simp

theorem exists_transfer_of_annulus {k : ι → ℝ} {i j : ι} (hki : 0 < k i) (hkj : 0 < k j)
    {ξ : E3} (h1 : |k i - k j| ≤ 2 * π * ‖ξ‖) (h2 : 2 * π * ‖ξ‖ ≤ k i + k j) :
    ∃ θ' θ : E3, ‖θ'‖ = 1 ∧ ‖θ‖ = 1 ∧ k i • θ' - k j • θ = (2 * π) • ξ := by
  have hn : ‖(2 * π) • ξ‖ = 2 * π * ‖ξ‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  exact exists_unit_transfer hki hkj _ (hn ▸ h1) (hn ▸ h2)

/-- Fixed-energy uniqueness: Born data for all unit directions determine `𝓕 V_ij` on the
closed annulus `|k_i - k_j| ≤ 2π‖ξ‖ ≤ k_i + k_j`. -/
theorem fourier_eq_of_bornAmp_eq {V V' : E3 → Matrix ι ι ℂ} {k : ι → ℝ} {i j : ι}
    (hki : 0 < k i) (hkj : 0 < k j)
    (h : ∀ θ' θ : E3, ‖θ'‖ = 1 → ‖θ‖ = 1 → bornAmp V k θ' θ i j = bornAmp V' k θ' θ i j)
    {ξ : E3} (h1 : |k i - k j| ≤ 2 * π * ‖ξ‖) (h2 : 2 * π * ‖ξ‖ ≤ k i + k j) :
    𝓕 (fun x => V x i j) ξ = 𝓕 (fun x => V' x i j) ξ := by
  obtain ⟨θ', θ, h1', h2', he⟩ := exists_transfer_of_annulus hki hkj h1 h2
  rw [fourier_eq_bornAmp V k i j ξ he, fourier_eq_bornAmp V' k i j ξ he, h θ' θ h1' h2']

/-- Fixed-energy stability: a uniform Born data error `ε` gives a Fourier error `≤ 4πε` on the
annulus. -/
theorem norm_fourier_sub_le {V V' : E3 → Matrix ι ι ℂ} {k : ι → ℝ} {i j : ι}
    (hki : 0 < k i) (hkj : 0 < k j) {ε : ℝ}
    (h : ∀ θ' θ : E3, ‖θ'‖ = 1 → ‖θ‖ = 1 → ‖bornAmp V k θ' θ i j - bornAmp V' k θ' θ i j‖ ≤ ε)
    {ξ : E3} (h1 : |k i - k j| ≤ 2 * π * ‖ξ‖) (h2 : 2 * π * ‖ξ‖ ≤ k i + k j) :
    ‖𝓕 (fun x => V x i j) ξ - 𝓕 (fun x => V' x i j) ξ‖ ≤ 4 * π * ε := by
  obtain ⟨θ', θ, h1', h2', he⟩ := exists_transfer_of_annulus hki hkj h1 h2
  rw [fourier_eq_bornAmp V k i j ξ he, fourier_eq_bornAmp V' k i j ξ he, ← mul_sub, norm_mul,
    norm_neg, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg pi_pos.le]
  gcongr
  exact h θ' θ h1' h2'

/-- Channel wavenumbers at a high enough energy put any nonzero `ξ` in the annulus. -/
theorem exists_energy_annulus (thr : ι → ℝ) (E0 : ℝ) (i j : ι) {ξ : E3} (hξ : ξ ≠ 0) :
    ∃ E, E0 < E ∧ 0 < chanK E thr i ∧ 0 < chanK E thr j ∧
      |chanK E thr i - chanK E thr j| ≤ 2 * π * ‖ξ‖ ∧
      2 * π * ‖ξ‖ ≤ chanK E thr i + chanK E thr j := by
  set ρ := 2 * π * ‖ξ‖
  have hρ : 0 < ρ := by have := norm_pos_iff.2 hξ; positivity
  set s := ρ + |thr j - thr i| / ρ
  have hs : ρ ≤ s := le_add_of_nonneg_right (by positivity)
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = abs E0 + abs (thr i) + abs (thr j) + s ^ 2 + 1 := ⟨_, rfl⟩
  have hai := le_abs_self (thr i); have haj := le_abs_self (thr j)
  have ha0 := le_abs_self E0; have hs2 := sq_nonneg s
  have hn0 := abs_nonneg E0; have hni := abs_nonneg (thr i); have hnj := abs_nonneg (thr j)
  refine ⟨E, by linarith, ?_⟩
  have hsi : s ≤ chanK E thr i := by
    exact (le_abs_self s).trans (Real.abs_le_sqrt (by linarith))
  have hsj : s ≤ chanK E thr j := by
    exact (le_abs_self s).trans (Real.abs_le_sqrt (by linarith))
  set ki := chanK E thr i
  set kj := chanK E thr j
  have hki : 0 < ki := by linarith
  have hkj : 0 < kj := by linarith
  refine ⟨hki, hkj, ?_, by linarith⟩
  have hsq : (ki - kj) * (ki + kj) = thr j - thr i := by
    rw [← chanK_sq_sub_sq (by linarith : thr i ≤ E) (by linarith : thr j ≤ E)]; ring
  have habs : |ki - kj| * (ki + kj) = |thr j - thr i| := by
    rw [← hsq, abs_mul, abs_of_pos (by linarith : 0 < ki + kj)]
  have hρs : ρ * s = ρ ^ 2 + |thr j - thr i| := by
    simp only [s]; field_simp
  have : |ki - kj| * (ki + kj) ≤ ρ * (ki + kj) := by
    rw [habs]
    nlinarith [sq_nonneg ρ]
  exact le_of_mul_le_mul_right this (by linarith)

theorem fourier_sub_eq {f g : E3 → ℂ} (hf : Integrable f) (hg : Integrable g) (ξ : E3) :
    𝓕 (fun x => f x - g x) ξ = 𝓕 f ξ - 𝓕 g ξ := by
  simp only [Real.fourier_eq, smul_sub]
  exact integral_sub ((Real.fourierIntegral_convergent_iff ξ).2 hf)
    ((Real.fourierIntegral_convergent_iff ξ).2 hg)

/-- Fourier uniqueness off the origin for continuous integrable functions. -/
theorem eq_of_fourier_eq_of_ne_zero {f g : E3 → ℂ} (hfc : Continuous f) (hgc : Continuous g)
    (hf : Integrable f) (hg : Integrable g) (h : ∀ ξ, ξ ≠ 0 → 𝓕 f ξ = 𝓕 g ξ) : f = g := by
  have hw0 : 𝓕 (f - g) =ᵐ[volume] 0 := by
    have hne : ∀ᵐ ξ : E3 ∂volume, ξ ≠ 0 := by
      rw [ae_iff]; simp
    filter_upwards [hne] with ξ hξ
    have := fourier_sub_eq hf hg ξ
    rw [h ξ hξ, sub_self] at this
    exact this
  have hwi : Integrable (𝓕 (f - g)) := (integrable_zero E3 ℂ volume).congr hw0.symm
  funext x
  have hx := (hf.sub hg).fourierInv_fourier_eq hwi (hfc.sub hgc).continuousAt (v := x)
  rw [Real.fourierInv_congr_ae hw0] at hx
  simp [Real.fourierInv_eq] at hx
  exact sub_eq_zero.1 hx.symm

/-- Multi-energy uniqueness: Born data at all energies above `E0`, all unit directions, determine
the coupling `V_ij` (continuous, integrable) exactly. -/
theorem eq_of_bornAmp_eq_energies (thr : ι → ℝ) (E0 : ℝ) {V V' : E3 → Matrix ι ι ℂ} {i j : ι}
    (hc : Continuous fun x => V x i j) (hc' : Continuous fun x => V' x i j)
    (hi : Integrable fun x => V x i j) (hi' : Integrable fun x => V' x i j)
    (h : ∀ E, E0 < E → ∀ θ' θ : E3, ‖θ'‖ = 1 → ‖θ‖ = 1 →
      bornAmp V (chanK E thr) θ' θ i j = bornAmp V' (chanK E thr) θ' θ i j) :
    (fun x => V x i j) = fun x => V' x i j := by
  refine eq_of_fourier_eq_of_ne_zero hc hc' hi hi' fun ξ hξ => ?_
  obtain ⟨E, hE, hki, hkj, h1, h2⟩ := exists_energy_annulus thr E0 i j hξ
  exact fourier_eq_of_bornAmp_eq hki hkj (h E hE) h1 h2

end Born


section FarField

variable {ι : Type*}

open Filter Topology

/-- Outgoing Helmholtz Green's function `e^{ik|z|}/(4π|z|)` of `-(Δ + k²)`. -/
def greenOut (k : ℝ) (z : E3) : ℂ := Complex.exp (↑(k * ‖z‖) * I) / (4 * π * ‖z‖)

/-- First-Born scattered wave in channel `i` from a plane wave in channel `j`:
`ψ₁ᵢ(x) = -∫ G_{kᵢ}(x - y) Vᵢⱼ(y) e^{i kⱼ ⟨θ, y⟩} dy`. -/
def bornField (V : E3 → Matrix ι ι ℂ) (k : ι → ℝ) (θ : E3) (i j : ι) (x : E3) : ℂ :=
  -∫ y, greenOut (k i) (x - y) * (V y i j * planeWave (k j) θ y)

theorem norm_smul_sub_eq {θ' y : E3} {r : ℝ} (hr : 0 < r) :
    ‖r • θ' - y‖ = r * ‖θ' - r⁻¹ • y‖ := by
  have : r • θ' - y = r • (θ' - r⁻¹ • y) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  rw [this, norm_smul, Real.norm_of_nonneg hr.le]

theorem tendsto_div_norm_smul_sub {θ' : E3} (hθ' : ‖θ'‖ = 1) (y : E3) :
    Tendsto (fun r : ℝ => r / ‖r • θ' - y‖) atTop (𝓝 1) := by
  have hc : Tendsto (fun r : ℝ => (‖θ' - r⁻¹ • y‖)⁻¹) atTop (𝓝 1) := by
    have h0 : Tendsto (fun r : ℝ => θ' - r⁻¹ • y) atTop (𝓝 (θ' - (0 : ℝ) • y)) :=
      tendsto_const_nhds.sub (tendsto_inv_atTop_zero.smul_const y)
    rw [zero_smul, sub_zero] at h0
    have := (h0.norm).inv₀ (by rw [hθ']; norm_num)
    rwa [hθ', inv_one] at this
  refine hc.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [norm_smul_sub_eq hr, div_mul_eq_div_div, div_self hr.ne', one_div]

theorem tendsto_norm_smul_sub_sub {θ' : E3} (hθ' : ‖θ'‖ = 1) (y : E3) :
    Tendsto (fun r : ℝ => ‖r • θ' - y‖ - r) atTop (𝓝 (-⟪θ', y⟫)) := by
  have hΦ : Tendsto (fun s : ℝ => (-2 * ⟪θ', y⟫ + s * ‖y‖ ^ 2) / (‖θ' - s • y‖ + 1)) (𝓝 0)
      (𝓝 (-⟪θ', y⟫)) := by
    have hn : Tendsto (fun s : ℝ => -2 * ⟪θ', y⟫ + s * ‖y‖ ^ 2) (𝓝 0)
        (𝓝 (-2 * ⟪θ', y⟫ + 0 * ‖y‖ ^ 2)) :=
      tendsto_const_nhds.add (tendsto_id.mul tendsto_const_nhds)
    have hd : Tendsto (fun s : ℝ => ‖θ' - s • y‖ + 1) (𝓝 0) (𝓝 (‖θ' - (0 : ℝ) • y‖ + 1)) :=
      ((tendsto_const_nhds.sub (tendsto_id.smul tendsto_const_nhds)).norm).add tendsto_const_nhds
    have := hn.div hd (by positivity)
    convert this using 2
    simp only [zero_mul, add_zero, zero_smul, sub_zero, hθ']; ring
  refine (hΦ.comp tendsto_inv_atTop_zero).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  simp only [Function.comp]
  have ha : ‖r • θ' - y‖ ^ 2 = r ^ 2 - 2 * r * ⟪θ', y⟫ + ‖y‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hr.le, hθ', inner_smul_left]
    simp; ring
  have hN : ‖θ' - r⁻¹ • y‖ = ‖r • θ' - y‖ / r := by
    rw [norm_smul_sub_eq hr]; field_simp
  rw [hN]
  have hpos : 0 < ‖r • θ' - y‖ + r := by positivity
  field_simp
  nlinarith [ha]

theorem bornPhase_mul_eq (k : ι → ℝ) (θ' θ : E3) (i j : ι) (y : E3) (v : ℂ) :
    Complex.exp (↑(k i * -⟪θ', y⟫) * I) * (v * planeWave (k j) θ y) =
      bornPhase k θ' θ i j y * v := by
  rw [bornPhase, planeWave, mul_left_comm, ← Complex.exp_add, mul_comm]
  congr 2
  push_cast; ring

/-- **Far field of the matrix Born wave**: for a continuous compactly supported coupling `V_ij`,
`r e^{-i kᵢ r} ψ₁ᵢ(r θ') → f^B_{ij}(θ', θ)` as `r → ∞` along any unit direction `θ'`. -/
theorem tendsto_bornField (V : E3 → Matrix ι ι ℂ) (k : ι → ℝ) {θ' : E3} (hθ' : ‖θ'‖ = 1)
    (θ : E3) (i j : ι) (hc : Continuous fun y => V y i j)
    (hs : HasCompactSupport fun y => V y i j) :
    Tendsto (fun r : ℝ => ↑r * Complex.exp (-(↑(k i * r) * I)) * bornField V k θ i j (r • θ'))
      atTop (𝓝 (bornAmp V k θ' θ i j)) := by
  set g : E3 → ℂ := fun y => V y i j * planeWave (k j) θ y with hg_def
  have hgc : Continuous g := hc.mul (by unfold planeWave; fun_prop)
  have hgs : HasCompactSupport g := hs.mul_right
  have hgi : Integrable g := hgc.integrable_of_hasCompactSupport hgs
  obtain ⟨R, hR⟩ : ∃ R, tsupport g ⊆ Metric.closedBall 0 R :=
    hgs.isCompact.isBounded.subset_closedBall 0
  clear_value g
  set F : ℝ → E3 → ℂ := fun r y =>
    ↑r * Complex.exp (-(↑(k i * r) * I)) * -(greenOut (k i) (r • θ' - y) * g y) with hF
  have hlhs : ∀ r : ℝ, ↑r * Complex.exp (-(↑(k i * r) * I)) * bornField V k θ i j (r • θ') =
      ∫ y, F r y := by
    intro r
    rw [bornField, ← integral_neg, ← integral_const_mul, hF, hg_def]
  have hrhs : bornAmp V k θ' θ i j = ∫ y, -(1 / (4 * π)) * (bornPhase k θ' θ i j y * V y i j) := by
    rw [bornAmp, integral_const_mul]
  simp_rw [hlhs]
  rw [hrhs]
  refine tendsto_integral_filter_of_dominated_convergence (fun y => (1 / (2 * π)) * ‖g y‖) ?_ ?_
    (hgi.norm.const_mul _) ?_
  · refine Eventually.of_forall fun r => ?_
    have : Measurable fun y : E3 => greenOut (k i) (r • θ' - y) := by
      unfold greenOut; fun_prop
    exact (aestronglyMeasurable_const.mul
      (this.aestronglyMeasurable.mul hgc.aestronglyMeasurable).neg)
  · filter_upwards [eventually_gt_atTop (2 * |R| + 1)] with r hr
    refine Eventually.of_forall fun y => ?_
    by_cases hy : g y = 0
    · simp [hF, hy]
    have hyR : ‖y‖ ≤ |R| := by
      have := hR (subset_tsupport g hy)
      rw [Metric.mem_closedBall, dist_zero_right] at this
      exact this.trans (le_abs_self R)
    have hr0 : 0 < r := by linarith [abs_nonneg R]
    have ha : r / 2 ≤ ‖r • θ' - y‖ := by
      have := norm_sub_norm_le (r • θ') y
      rw [norm_smul, Real.norm_of_nonneg hr0.le, hθ', mul_one] at this
      linarith
    have ha0 : 0 < ‖r • θ' - y‖ := by linarith
    simp only [hF, ofReal_mul, greenOut, mul_neg, norm_neg, Complex.norm_mul, norm_real,
      Real.norm_of_nonneg hr0.le, norm_exp, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero,
      sub_zero, I_re, mul_im, zero_mul, add_zero, I_im, mul_one, sub_self, neg_zero, Real.exp_zero,
      Complex.norm_div, Complex.norm_ofNat, norm_eq_abs, abs_of_pos pi_pos, abs_norm, one_div,
      _root_.mul_inv_rev, ge_iff_le]
    have h2 : r / (4 * π * ‖r • θ' - y‖) ≤ 1 / (2 * π) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pi_pos]
    calc _ = r / (4 * π * ‖r • θ' - y‖) * ‖g y‖ := by field_simp
      _ ≤ 1 / (2 * π) * ‖g y‖ := by gcongr
      _ = _ := by ring
  · refine Eventually.of_forall fun y => ?_
    have hlim : Tendsto (fun r : ℝ => -(1 / (4 * π)) *
        (Complex.exp (↑(k i * (‖r • θ' - y‖ - r)) * I) * ↑(r / ‖r • θ' - y‖)) * g y) atTop
        (𝓝 (-(1 / (4 * π)) * (Complex.exp (↑(k i * -⟪θ', y⟫) * I) * ↑(1 : ℝ)) * g y)) := by
      refine ((tendsto_const_nhds.mul ?_).mul tendsto_const_nhds)
      refine Tendsto.mul ?_ ?_
      · have hcont : Continuous fun t : ℝ => Complex.exp (↑(k i * t) * I) := by fun_prop
        exact (hcont.tendsto _).comp (tendsto_norm_smul_sub_sub hθ' y)
      · exact (Complex.continuous_ofReal.tendsto _).comp (tendsto_div_norm_smul_sub hθ' y)
    rw [Complex.ofReal_one, mul_one, mul_assoc, hg_def, bornPhase_mul_eq] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop ‖y‖] with r hr
    have hr0 : 0 < r := lt_of_le_of_lt (norm_nonneg y) hr
    have ha0 : 0 < ‖r • θ' - y‖ := by
      have := norm_sub_norm_le (r • θ') y
      rw [norm_smul, Real.norm_of_nonneg hr0.le, hθ', mul_one] at this
      linarith
    simp only [hF, greenOut]
    have hne : (‖r • θ' - y‖ : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast pi_pos.ne'
    rw [show (↑(k i * (‖r • θ' - y‖ - r)) * I : ℂ) =
      ↑(k i * ‖r • θ' - y‖) * I + -(↑(k i * r) * I) by push_cast; ring, Complex.exp_add]
    push_cast
    field_simp
    rw [hg_def]

end FarField


section Assembly

variable {ι : Type*}

theorem coordLap_const_mul (c : ℂ) (u : E3 → ℂ) (x : E3) :
    coordLap (fun y => c * u y) x = c * coordLap u x := by
  simp only [coordLap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [show (fun s : ℝ => c * u (x + s • EuclideanSpace.single l 1)) =
    fun s => c * (fun s : ℝ => u (x + s • EuclideanSpace.single l 1)) s from rfl,
    deriv_const_mul_field', deriv_const_mul_field']

/-- Free coupled-channel equation: in an open channel `i`, `uᵢ = cᵢ e^{i kᵢ ⟨θ, x⟩}` with
`kᵢ = √(E - thrᵢ)` solves `-Δuᵢ + (thrᵢ - E) uᵢ = 0`. -/
theorem free_coupled_planeWave {E : ℝ} {thr : ι → ℝ} {i : ι} (hi : thr i ≤ E) {θ : E3}
    (hθ : ‖θ‖ = 1) (c : ℂ) (x : E3) :
    -coordLap (fun y => c * planeWave (chanK E thr i) θ y) x +
      ↑(thr i - E) * (c * planeWave (chanK E thr i) θ x) = 0 := by
  rw [coordLap_const_mul, coordLap_planeWave, hθ, chanK_sq hi]
  push_cast; ring

/-- Born K-matrix on the open channels × a finite set of directions `dir`, with real
normalization `c`: `K_{(i,a),(j,b)} = c √(kᵢ kⱼ) f^B_{ij}(dir a, dir b)`. -/
def bornK (V : E3 → Matrix ι ι ℂ) (E : ℝ) (thr : ι → ℝ) (c : ℝ) {D : Type*} (dir : D → E3) :
    Matrix ({i // thr i < E} × D) ({i // thr i < E} × D) ℂ :=
  fun a b => ↑(c * Real.sqrt (chanK E thr a.1 * chanK E thr b.1)) *
    bornAmp V (chanK E thr) (dir a.2) (dir b.2) a.1 b.1

theorem bornK_isHermitian (V : E3 → Matrix ι ι ℂ) (hV : ∀ x, (V x).IsHermitian) (E : ℝ)
    (thr : ι → ℝ) (c : ℝ) {D : Type*} (dir : D → E3) : (bornK V E thr c dir).IsHermitian := by
  refine Matrix.IsHermitian.ext fun a b => ?_
  simp only [bornK, star_mul', Complex.star_def, Complex.conj_ofReal]
  rw [bornAmp_conj V hV, mul_comm (chanK E thr b.1)]

variable [Fintype ι] [DecidableEq ι]

/-- Born-unitarized S-matrix on the open channels (Cayley transform of the Born K-matrix). -/
def bornS (V : E3 → Matrix ι ι ℂ) (E : ℝ) (thr : ι → ℝ) (c : ℝ) {D : Type*} [Fintype D]
    [DecidableEq D] (dir : D → E3) :
    Matrix ({i // thr i < E} × D) ({i // thr i < E} × D) ℂ :=
  cayleyS (bornK V E thr c dir)

theorem bornS_mem_unitary (V : E3 → Matrix ι ι ℂ) (hV : ∀ x, (V x).IsHermitian) (E : ℝ)
    (thr : ι → ℝ) (c : ℝ) {D : Type*} [Fintype D] [DecidableEq D] (dir : D → E3) :
    bornS V E thr c dir ∈ unitaryGroup _ ℂ :=
  cayleyS_mem_unitary (bornK_isHermitian V hV E thr c dir)

/-- **Multi-channel quantum coupled-channel scattering in `ℝ³`** (Born level). For a Hermitian
matrix potential with continuous, compactly supported entries:
channel `i` propagates (`kᵢ > 0`) iff `thrᵢ < E`; the Born-unitarized S-matrix on the open
channels is unitary; the Born amplitude is reciprocal, `f^B_{ij}(θ', θ) = conj f^B_{ji}(θ, θ')`;
it is the far field of the first-Born wave; it equals `-(1/4π) 𝓕Vᵢⱼ((kᵢθ' - kⱼθ)/2π)`; and Born
data at all energies above any `E0` determine every entry `Vᵢⱼ`. -/
theorem multiChannelQuantumCoupledChannel3D (V : E3 → Matrix ι ι ℂ) (thr : ι → ℝ)
    (hV : ∀ x, (V x).IsHermitian) (hc : ∀ i j, Continuous fun x => V x i j)
    (hs : ∀ i j, HasCompactSupport fun x => V x i j) :
    (∀ E i, 0 < chanK E thr i ↔ thr i < E) ∧
    (∀ E (c : ℝ) {D : Type} [Fintype D] [DecidableEq D] (dir : D → E3),
      bornS V E thr c dir ∈ unitaryGroup _ ℂ) ∧
    (∀ (k : ι → ℝ) θ' θ i j, conj (bornAmp V k θ θ' j i) = bornAmp V k θ' θ i j) ∧
    (∀ (k : ι → ℝ) θ' θ i j, ‖θ'‖ = 1 →
      Filter.Tendsto (fun r : ℝ => ↑r * Complex.exp (-(↑(k i * r) * I)) *
        bornField V k θ i j (r • θ')) Filter.atTop (nhds (bornAmp V k θ' θ i j))) ∧
    (∀ (k : ι → ℝ) θ' θ i j, bornAmp V k θ' θ i j =
      -(1 / (4 * π)) * 𝓕 (fun x => V x i j) ((2 * π)⁻¹ • (k i • θ' - k j • θ))) ∧
    (∀ (V' : E3 → Matrix ι ι ℂ) (E0 : ℝ), (∀ i j, Continuous fun x => V' x i j) →
      (∀ i j, HasCompactSupport fun x => V' x i j) →
      (∀ E, E0 < E → ∀ θ' θ : E3, ‖θ'‖ = 1 → ‖θ‖ = 1 → ∀ i j,
        bornAmp V (chanK E thr) θ' θ i j = bornAmp V' (chanK E thr) θ' θ i j) → V = V') := by
  refine ⟨fun E i => chanK_pos_iff E thr i, fun E c D _ _ dir => bornS_mem_unitary V hV E thr c dir,
    fun k θ' θ i j => bornAmp_conj V hV k θ' θ i j,
    fun k θ' θ i j hθ' => tendsto_bornField V k hθ' θ i j (hc i j) (hs i j),
    fun k θ' θ i j => bornAmp_eq_fourier V k θ' θ i j, ?_⟩
  intro V' E0 hc' hs' h
  funext x; ext i j
  have := eq_of_bornAmp_eq_energies thr E0 (hc i j) (hc' i j)
    ((hc i j).integrable_of_hasCompactSupport (hs i j))
    ((hc' i j).integrable_of_hasCompactSupport (hs' i j))
    fun E hE θ' θ h1 h2 => h E hE θ' θ h1 h2 i j
  exact congrFun this x

end Assembly

end MathlibExt.Analysis.Scattering.MultiChannelQuantumCoupledChannel3D
