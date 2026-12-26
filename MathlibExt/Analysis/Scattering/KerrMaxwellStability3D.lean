/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.QuadGradWiener3D

/-!
# Log stability for `∇×∇×u − k²u + q(x)|u|²u = 0` on a cube: frozen statement (rung R0)

Line "Kerr coefficient in time-harmonic Maxwell" (paper step
`diffraction-tomography/kerr/PAPER_STEP.md`, Theorem K, which passed an independent review with
fixes on 2026-12-26). This file **fixes the statement** `KerrStabThmK : Prop`; it is **not proved here**.
Later rungs (R1 forward problem, R2 Green identity and uniqueness, R3 polarization, R4 plane-wave
design, R5 assembly, R6 a pair with `q ≠ q′`) must prove exactly this statement.

Wording: first stability estimate for the Kerr coefficient in time-harmonic Maxwell; uniqueness
known (Assylbekov–Zhou; Cârstea; Lu); stability results exist for scalar nonlinear
Helmholtz/Schrödinger problems (Lu–Salo–Xu 2111.13446 and others); medium confidence.
Nothing here proves it.

The cube, the derivatives and the cutoff cube `K` are those of the quadratic-gradient line
(`QuadGradStability3D`, #1419); the complex partial derivative `pdC` is that of `QuadGradWiener3D`.

## Scope, stated openly

* Domain: the cube `Q = (0,π)³` with a perfectly conducting boundary (tangential data).
  Coefficient `q`: **real** (lossless Kerr), `C⁴`, support in `K = [a, π−a]³`, with
  `‖Δq‖, ‖Δ∂ⱼq‖, ‖Δ∂ᵢ∂ⱼq‖ ≤ M` in `L²`. The paper step allows complex `q`; that generalization is
  not frozen. The fields are complex (`ℂ³`-valued), as they must be for plane waves.
* Wave number: `k > 0` with `k² ∈ ℤ + ½`, so `k²` is never a PEC eigenvalue `|n|²` of the cube.
* **Small full-field data.** The data are small full fields v (C⁴ size ≤ ρ₀) solving
  ∇×∇×v = k²v, not a boundary-trace norm. They are entire `C⁴` fields (`curlG`, global derivatives);
  the paper's size `M(v)` is bounded by `C(a,χ)‖v‖_{C⁴(Q̄)}`. The paper step said `C⁵`; `C⁴` is
  enough
  (two derivatives in the `W²` weight plus `Δ` in Lemma W).
* Solutions: `u ∈ C²(Q̄)` solving the equation in `Q` (`curlW`, derivatives within `Q̄`), with the
  tangential components of `u` equal to those of `v` on `∂Q`, and `u − v` small in the paper's
  space `W²,𝒫`: `Σⱼ Σₙ (1+|n|₁)² |pecCoeff (u − v) j n| ≤ r₀` (mixed cos/sin coefficients, which are
  the Fourier coefficients of the PEC-parity extension).
* **Data hypothesis, Neumann-map form** (as #1422): for every admissible datum there is a small
  solution for each coefficient, and their tangential curls `ν×(∇×u)` are `δ`-close in `L²(∂Q)`.
  Since the conclusion is stated only for `ρ₀, r₀ ≤ r₁`, a later rung (R2) must prove that small
  solutions are unique there, from the Fourier side (Green's identity against the PEC modes and
  the contraction of R1); then this is "the impedance maps are `δ`-close". For `r₀` much smaller
  than `ρ₀³` the hypothesis can fail for every `q ≠ 0` (the small solution may leave the ball), so
  that corner of the statement is weak but not false.
* Conclusion: `‖q − q′‖_{L²(Q)} ≤ C (log 1/δ)⁻⁴`. The paper constant is
  `C = √(36M²+1)(25√3π)⁴`; the frozen statement only asks for some `C` (and some `δ₀`, which in the
  paper is astronomically small).

Non-vacuity: shown only for q = q′ (q = q′ = 0, u = v). No pair with q ≠ q′ meeting the
hypothesis is built here (rung R6). Proved here: `kClass_zero`, `exists_kClass_ne_zero` (a nonzero
`C^∞` bump), `isSmallSolK_zero`, `kDataClose_zero`, and `isMaxData_planeWave`: every complex plane
wave `p e^{iζ·x}` with `ζ·ζ = k²` and `p·ζ = 0` (bilinear) is a datum (reused in R4), with the real
instance `exists_isMaxData_ne_zero`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Real Filter Topology

namespace MathlibExt.Analysis.Scattering.KerrMaxwellStability3D

open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.QuadGradForward3D

/-- Complex vector fields on `ℝ³`. -/
abbrev VF := R3 → Fin 3 → ℂ

/-- Partial derivative within `Q̄` of a complex scalar field. -/
def pdWC (i : Fin 3) (f : R3 → ℂ) (x : R3) : ℂ := fderivWithin ℝ f cubeQc x (Pi.single i 1)

/-- `∇×E` with derivatives within `Q̄` (for solutions). -/
def curlW (E : VF) (x : R3) : Fin 3 → ℂ :=
  ![pdWC 1 (fun y => E y 2) x - pdWC 2 (fun y => E y 1) x,
    pdWC 2 (fun y => E y 0) x - pdWC 0 (fun y => E y 2) x,
    pdWC 0 (fun y => E y 1) x - pdWC 1 (fun y => E y 0) x]

/-- `∇×E` with global derivatives (for data). -/
def curlG (E : VF) (x : R3) : Fin 3 → ℂ :=
  ![pdC 1 (fun y => E y 2) x - pdC 2 (fun y => E y 1) x,
    pdC 2 (fun y => E y 0) x - pdC 0 (fun y => E y 2) x,
    pdC 0 (fun y => E y 1) x - pdC 1 (fun y => E y 0) x]

/-- `|z|² = Σᵢ |zᵢ|²` (Hermitian), a real number. -/
def nsq (z : Fin 3 → ℂ) : ℝ := ∑ i, ‖z i‖ ^ 2

/-- The class `𝒦(a, M)`: real `q`, `C⁴`, support in `K`, `‖Δq‖, ‖Δ∂ⱼq‖, ‖Δ∂ᵢ∂ⱼq‖ ≤ M` in `L²`. -/
def KClass (a M : ℝ) (q : R3 → ℝ) : Prop :=
  ContDiff ℝ 4 q ∧ tsupport q ⊆ cubeK a ∧ ∫ x, (lap q x) ^ 2 ≤ M ^ 2 ∧
    (∀ j, ∫ x, (lap (pd j q) x) ^ 2 ≤ M ^ 2) ∧ ∀ i j, ∫ x, (lap (pd i (pd j q)) x) ^ 2 ≤ M ^ 2

/-- Data: entire `C⁴` fields with `∇×∇×v = k²v`. -/
def IsMaxData (k : ℝ) (v : VF) : Prop :=
  ContDiff ℝ 4 v ∧ ∀ x, curlG (curlG v) x = ((k ^ 2 : ℝ) : ℂ) • v x

/-- `‖v‖_{C⁴(Q̄)} ≤ ρ`. -/
def C4LeV (v : VF) (ρ : ℝ) : Prop :=
  ∀ x ∈ cubeQc, ∀ n ≤ 4, ‖iteratedFDeriv ℝ n v x‖ ≤ ρ

/-- Mixed (PEC-parity) coefficient of component `j` of `w`: cosine in `xⱼ`, sine in the other
variables. Its modulus is that of the `n`-th Fourier coefficient of the PEC-parity extension of
`w` to the `2π`-torus. -/
def pecCoeff (w : VF) (j : Fin 3) (n : Fin 3 → ℤ) : ℂ :=
  ((1 / π ^ 3 : ℝ) : ℂ) * ∫ x in cubeQ, w x j *
    ∏ i, (((if i = j then Real.cos (n i * x i) else Real.sin (n i * x i)) : ℝ) : ℂ)

/-- `|n|₁ = Σᵢ |nᵢ|`. -/
def n1Norm (n : Fin 3 → ℤ) : ℝ := ∑ i, |((n i : ℤ) : ℝ)|

/-- `‖w‖_{W²,𝒫} ≤ r`: `Σⱼ Σₙ (1+|n|₁)² |pecCoeff w j n| ≤ r` (each series summable). -/
def W2PNormLe (w : VF) (r : ℝ) : Prop :=
  (∀ j, Summable (fun n => (1 + n1Norm n) ^ 2 * ‖pecCoeff w j n‖)) ∧
    ∑ j, ∑' n, (1 + n1Norm n) ^ 2 * ‖pecCoeff w j n‖ ≤ r

/-- `u` is a small solution for `q` with tangential data `v`: `u ∈ C²(Q̄)`,
`∇×∇×u − k²u + q|u|²u = 0` in `Q`, `ν×u = ν×v` on `∂Q`, `‖u − v‖_{W²,𝒫} ≤ r₀`. -/
def IsSmallSolK (q : R3 → ℝ) (k r₀ : ℝ) (v u : VF) : Prop :=
  ContDiffOn ℝ 2 u cubeQc ∧
    (∀ x ∈ cubeQ,
      curlW (curlW u) x - ((k ^ 2 : ℝ) : ℂ) • u x + ((q x * nsq (u x) : ℝ) : ℂ) • u x = 0) ∧
    (∀ x ∈ cubeQc, ∀ i, (x i = 0 ∨ x i = π) → ∀ j, j ≠ i → u x j = v x j) ∧
    W2PNormLe (fun x => u x - v x) r₀

/-- `‖ν×(∇×f)‖²_{L²(∂Q)}`, face by face: on `xᵢ = 0, π` the components `j ≠ i` of `∇×f`. -/
def tanCurlSq (f : VF) : ℝ :=
  ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
    ((∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π), ‖curlW f (Fin.insertNth i 0 y) j‖ ^ 2) +
      ∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π), ‖curlW f (Fin.insertNth i π y) j‖ ^ 2)

/-- Data hypothesis, Neumann-map form: for every small datum `v` there are small solutions `u`
(for `q`) and `u′` (for `q′`) with `‖ν×∇×u − ν×∇×u′‖_{L²(∂Q)} ≤ δ`. -/
def KDataClose (k ρ₀ r₀ δ : ℝ) (q q' : R3 → ℝ) : Prop :=
  ∀ v, IsMaxData k v → C4LeV v ρ₀ → ∃ u u', IsSmallSolK q k r₀ v u ∧ IsSmallSolK q' k r₀ v u' ∧
    tanCurlSq (fun x => u x - u' x) ≤ δ ^ 2

/-- **Theorem K** (frozen, not proved here): log stability of the Kerr coefficient `q` in
`∇×∇×u − k²u + q|u|²u = 0`. For `0 < a < π/2`, `M > 0` and `k > 0` with `k² ∈ ℤ + ½` there are
a constant `C > 0` and a radius `r₁ > 0` such that for data and solution sizes `ρ₀, r₀ ∈ (0, r₁]`
there is `δ₀` with `‖q − q′‖_{L²(Q)} ≤ C (log 1/δ)⁻⁴` whenever the tangential-curl maps are
`δ`-close, `δ ≤ δ₀`. `C` does not depend on `ρ₀, r₀` (they enter only `δ₀`). -/
def KerrStabThmK : Prop :=
  ∀ a : ℝ, 0 < a → a < π / 2 → ∀ M : ℝ, 0 < M → ∀ k : ℝ, 0 < k → (∃ m : ℤ, k ^ 2 = m + 1 / 2) →
    ∃ C : ℝ, 0 < C ∧ ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ ρ₀ r₀ : ℝ, 0 < ρ₀ → 0 < r₀ → ρ₀ ≤ r₁ → r₀ ≤ r₁ →
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 ∧
        ∀ q q' : R3 → ℝ, KClass a M q → KClass a M q' →
        ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → KDataClose k ρ₀ r₀ δ q q' →
          √(∫ x in cubeQ, (q x - q' x) ^ 2) ≤ C * Real.log (1 / δ) ^ (-4 : ℝ)

/-! ## Non-vacuity -/

lemma lap_pd_pd_zero (i j : Fin 3) : lap (pd i (pd j (fun _ : R3 => (0 : ℝ)))) = fun _ => 0 := by
  rw [pd_const, pd_const, lap_zero]

/-- The class is not empty: `q = 0`. -/
theorem kClass_zero (a M : ℝ) : KClass a M (fun _ => 0) := by
  refine ⟨contDiff_const, by simp [tsupport], ?_, fun j => ?_, fun i j => ?_⟩
  · rw [lap_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero]
    positivity
  · rw [pd_const, lap_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero]
    positivity
  · rw [lap_pd_pd_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero]
    positivity

lemma contDiff_pd {n : ℕ} {f : R3 → ℝ} (hf : ContDiff ℝ (n + 1) f) (j : Fin 3) :
    ContDiff ℝ n (pd j f) := by
  have : ContDiff ℝ n (fun x => fderiv ℝ f x) := hf.fderiv_right (by norm_cast)
  exact this.clm_apply contDiff_const

/-- `t² X ≤ M²` whenever `0 ≤ X`, `t = M / S` and `√X ≤ S − 1`. -/
lemma sq_mul_le_of_sqrt_le {M S X : ℝ} (hS : 0 < S) (hX : 0 ≤ X) (hle : √X ≤ S - 1) :
    (M / S) ^ 2 * X ≤ M ^ 2 := by
  have hs : √X ^ 2 = X := Real.sq_sqrt hX
  have h0 : 0 ≤ √X := Real.sqrt_nonneg X
  have hXS : X ≤ S ^ 2 := by nlinarith
  rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hXS (sq_nonneg M)]

/-- The class contains a nonzero member: a scaled `C^∞` bump in `K`. -/
theorem exists_kClass_ne_zero (a M : ℝ) (_ha : 0 < a) (ha' : a < π / 2) (hM : 0 < M) :
    ∃ q : R3 → ℝ, KClass a M q ∧ q ≠ 0 := by
  set c : R3 := fun _ => π / 2
  have hs : cubeK a ∈ 𝓝 c := by
    rw [cubeK]
    refine set_pi_mem_nhds finite_univ fun i _ => Icc_mem_nhds ?_ ?_ <;> simp [c] <;> linarith
  obtain ⟨f, hfK, hfc, hf, -, hf1⟩ := exists_contDiff_tsupport_subset (n := 4) hs
  have hf4 : ContDiff ℝ 4 f := hf
  have hf2 : ContDiff ℝ 2 f := hf4.of_le (by norm_num)
  have hd : Differentiable ℝ f := hf4.differentiable (by norm_num)
  have hpd3 : ∀ j, ContDiff ℝ 3 (pd j f) := fun j => contDiff_pd (n := 3) hf4 j
  have hpdd : ∀ j, Differentiable ℝ (pd j f) := fun j => (hpd3 j).differentiable (by norm_num)
  have hpp2 : ∀ i j, ContDiff ℝ 2 (pd i (pd j f)) := fun i j => contDiff_pd (n := 2) (hpd3 j) i
  set I := ∫ x, (lap f x) ^ 2
  set J : Fin 3 → ℝ := fun j => ∫ x, (lap (pd j f) x) ^ 2
  set L : Fin 3 → Fin 3 → ℝ := fun i j => ∫ x, (lap (pd i (pd j f)) x) ^ 2
  have hI : 0 ≤ I := integral_nonneg fun x => sq_nonneg _
  have hJ : ∀ j, 0 ≤ J j := fun j => integral_nonneg fun x => sq_nonneg _
  have hL : ∀ i j, 0 ≤ L i j := fun i j => integral_nonneg fun x => sq_nonneg _
  have hJs : ∀ j, √(J j) ≤ ∑ j, √(J j) := fun j =>
    Finset.single_le_sum (f := fun j => √(J j)) (fun _ _ => Real.sqrt_nonneg _) (Finset.mem_univ j)
  have hLs : ∀ i j, √(L i j) ≤ ∑ i, ∑ j, √(L i j) := fun i j =>
    (Finset.single_le_sum (f := fun j => √(L i j)) (fun _ _ => Real.sqrt_nonneg _)
      (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, √(L i j))
        (fun _ _ => Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _) (Finset.mem_univ i))
  have hJ0 : 0 ≤ ∑ j, √(J j) := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hL0 : 0 ≤ ∑ i, ∑ j, √(L i j) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  set S := √I + ∑ j, √(J j) + ∑ i, ∑ j, √(L i j) + 1
  have hS : 0 < S := by positivity
  set t := M / S
  have ht : 0 < t := div_pos hM hS
  set g : R3 → ℝ := fun x => t * f x
  refine ⟨g, ⟨contDiff_const.mul hf4, (tsupport_mul_subset_right).trans hfK, ?_, fun j => ?_,
    fun i j => ?_⟩, ?_⟩
  · rw [lap_const_mul t hf2]
    simp_rw [mul_pow]
    rw [integral_const_mul]
    exact sq_mul_le_of_sqrt_le hS hI (by simp only [S]; linarith [Real.sqrt_nonneg I])
  · rw [pd_const_mul t hd, lap_const_mul t ((hpd3 j).of_le (by norm_num))]
    simp_rw [mul_pow]
    rw [integral_const_mul]
    exact sq_mul_le_of_sqrt_le hS (hJ j) (by simp only [S]; linarith [hJs j, Real.sqrt_nonneg I])
  · rw [pd_const_mul t hd, pd_const_mul t (hpdd j), lap_const_mul t (hpp2 i j)]
    simp_rw [mul_pow]
    rw [integral_const_mul]
    exact sq_mul_le_of_sqrt_le hS (hL i j)
      (by simp only [S]; linarith [hLs i j, Real.sqrt_nonneg I])
  · intro h
    have h0 : t * f c = 0 := by simpa [g] using congrFun h c
    rw [hf1, mul_one] at h0
    exact ht.ne' h0

/-- At interior points, derivatives within `Q̄` are global derivatives. -/
lemma pdWC_eq_pdC (i : Fin 3) (f : R3 → ℂ) {x : R3} (hx : x ∈ cubeQ) : pdWC i f x = pdC i f x := by
  rw [pdWC, pdC, fderivWithin_of_mem_nhds (cubeQc_mem_nhds hx)]

lemma curlW_eq_curlG (E : VF) {x : R3} (hx : x ∈ cubeQ) : curlW E x = curlG E x := by
  simp only [curlW, curlG, pdWC_eq_pdC _ _ hx]

lemma curlW_curlW_eq (E : VF) {x : R3} (hx : x ∈ cubeQ) :
    curlW (curlW E) x = curlG (curlG E) x := by
  have hev : ∀ l : Fin 3, (fun y => curlW E y l) =ᶠ[𝓝 x] fun y => curlG E y l := fun l =>
    Filter.eventually_of_mem (isOpen_cubeQ.mem_nhds hx) fun y hy => by
      simp only [curlW_eq_curlG E hy]
  have hp : ∀ (i l : Fin 3), pdWC i (fun y => curlW E y l) x = pdC i (fun y => curlG E y l) x :=
    fun i l => by rw [pdWC_eq_pdC _ _ hx, pdC, pdC, (hev l).fderiv_eq]
  simp only [curlW, curlG] at hp ⊢
  simp only [hp]

/-- With `q = 0` the datum itself is a small solution. -/
lemma isSmallSolK_zero {k r₀ : ℝ} (hr₀ : 0 ≤ r₀) {v : VF} (hv : IsMaxData k v) :
    IsSmallSolK (fun _ => 0) k r₀ v v := by
  refine ⟨hv.1.contDiffOn.of_le (by norm_num), fun x hx => ?_, fun _ _ _ _ _ _ => rfl, ?_⟩
  · rw [curlW_curlW_eq v hx, hv.2 x]
    simp
  · have h0 : ∀ j n, pecCoeff (fun x => v x - v x) j n = 0 := fun j n => by
      simp [pecCoeff]
    simp only [W2PNormLe, h0, norm_zero, mul_zero, tsum_zero, Finset.sum_const_zero]
    exact ⟨fun _ => summable_zero, hr₀⟩

lemma tanCurlSq_sub_self (u : VF) : tanCurlSq (fun x => u x - u x) = 0 := by
  have h0 : ∀ i (x : R3), pdWC i (fun _ : R3 => (0 : ℂ)) x = 0 := fun i x => by
    simp [pdWC]
  have hc : curlW (fun x => u x - u x) = fun _ _ => 0 := by
    funext x l
    fin_cases l <;> simp [curlW, h0]
  simp only [tanCurlSq, hc]
  simp

/-- The data hypothesis is satisfiable: it holds for `q = q′ = 0`, every `δ`. -/
theorem kDataClose_zero (k ρ₀ : ℝ) {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (δ : ℝ) :
    KDataClose k ρ₀ r₀ δ (fun _ => 0) (fun _ => 0) := by
  intro v hv _
  refine ⟨v, v, isSmallSolK_zero hr₀ hv, isSmallSolK_zero hr₀ hv, ?_⟩
  rw [tanCurlSq_sub_self]
  positivity

/-! ## Plane waves are data (reused in R4) -/

/-- The real-linear phase `y ↦ i ζ·y` (bilinear in `ζ ∈ ℂ³`). -/
def pwL (ζ : Fin 3 → ℂ) : R3 →L[ℝ] ℂ :=
  ∑ m : Fin 3, (Complex.I * ζ m) • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj m))

lemma pwL_apply (ζ : Fin 3 → ℂ) (y : R3) : pwL ζ y = ∑ m, Complex.I * ζ m * (y m : ℂ) := by
  simp [pwL]

lemma pwL_single (ζ : Fin 3 → ℂ) (j : Fin 3) : pwL ζ (Pi.single j 1) = Complex.I * ζ j := by
  rw [pwL_apply, Fin.sum_univ_three]
  fin_cases j <;> simp

/-- The plane wave `p e^{iζ·x}`. -/
def planeWave (ζ p : Fin 3 → ℂ) : VF := fun y l => p l * Complex.exp (pwL ζ y)

lemma pdC_planeWave (ζ p : Fin 3 → ℂ) (j l : Fin 3) (x : R3) :
    pdC j (fun y => planeWave ζ p y l) x = Complex.I * ζ j * planeWave ζ p x l := by
  have h : HasFDerivAt (fun y => p l * Complex.exp (pwL ζ y))
      (p l • (Complex.exp (pwL ζ x) • pwL ζ)) x :=
    ((pwL ζ).hasFDerivAt.cexp).const_mul (p l)
  simp only [planeWave, pdC, h.fderiv]
  simp [pwL_single]
  ring

/-- `i ζ × p`. -/
def crossI (ζ p : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![Complex.I * ζ 1 * p 2 - Complex.I * ζ 2 * p 1,
    Complex.I * ζ 2 * p 0 - Complex.I * ζ 0 * p 2,
    Complex.I * ζ 0 * p 1 - Complex.I * ζ 1 * p 0]

lemma curlG_planeWave (ζ p : Fin 3 → ℂ) : curlG (planeWave ζ p) = planeWave ζ (crossI ζ p) := by
  funext x l
  fin_cases l <;>
    simp only [curlG, pdC_planeWave] <;> simp [planeWave, crossI] <;> ring

lemma crossI_crossI {ζ p : Fin 3 → ℂ} {κ : ℂ} (hζ : ∑ i, ζ i ^ 2 = κ) (hp : ∑ i, p i * ζ i = 0) :
    crossI ζ (crossI ζ p) = κ • p := by
  simp only [Fin.sum_univ_three] at hζ hp
  funext l
  fin_cases l <;> simp [crossI]
  · linear_combination -(-(ζ 1 * ζ 0 * p 1) + ζ 1 ^ 2 * p 0 + ζ 2 ^ 2 * p 0 - ζ 2 * ζ 0 * p 2) *
      Complex.I_sq + p 0 * hζ - ζ 0 * hp
  · linear_combination -(-(ζ 2 * ζ 1 * p 2) + ζ 2 ^ 2 * p 1 + ζ 0 ^ 2 * p 1 - ζ 0 * ζ 1 * p 0) *
      Complex.I_sq + p 1 * hζ - ζ 1 * hp
  · linear_combination -(-(ζ 0 * ζ 2 * p 0) + ζ 0 ^ 2 * p 2 + ζ 1 ^ 2 * p 2 - ζ 1 * ζ 2 * p 1) *
      Complex.I_sq + p 2 * hζ - ζ 2 * hp

lemma contDiff_planeWave (ζ p : Fin 3 → ℂ) {n : WithTop ℕ∞} : ContDiff ℝ n (planeWave ζ p) :=
  contDiff_pi.2 fun _ => contDiff_const.mul (Complex.contDiff_exp.comp (pwL ζ).contDiff)

/-- Every complex plane wave `p e^{iζ·x}` with `ζ·ζ = k²` and `p·ζ = 0` (bilinear) is a datum. -/
theorem isMaxData_planeWave {k : ℝ} {ζ p : Fin 3 → ℂ} (hζ : ∑ i, ζ i ^ 2 = ((k ^ 2 : ℝ) : ℂ))
    (hp : ∑ i, p i * ζ i = 0) : IsMaxData k (planeWave ζ p) := by
  refine ⟨contDiff_planeWave ζ p, fun x => ?_⟩
  rw [curlG_planeWave, curlG_planeWave, crossI_crossI hζ hp]
  funext l
  simp [planeWave, mul_assoc]

/-- The data class contains a nonzero field: `e₁ e^{ik x₃}`. -/
theorem exists_isMaxData_ne_zero (k : ℝ) : ∃ v : VF, IsMaxData k v ∧ v ≠ 0 := by
  refine ⟨planeWave ![0, 0, (k : ℂ)] ![1, 0, 0], isMaxData_planeWave ?_ ?_, fun h => ?_⟩
  · simp [Fin.sum_univ_three]
  · simp [Fin.sum_univ_three]
  · have := congrFun (congrFun h 0) 0
    simp [planeWave] at this

end MathlibExt.Analysis.Scattering.KerrMaxwellStability3D
