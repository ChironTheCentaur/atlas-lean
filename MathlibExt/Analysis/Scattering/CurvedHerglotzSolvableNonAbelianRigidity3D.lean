/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.CurvedHerglotzNonAbelianConnectionRigidity3D
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Curved-Metric 3D Herglotz Solvable / Borel Non-Abelian Connection & Higgs Rigidity

Extends arbitrary-amplitude (non-near-flat) 3D curved-metric nonlinear non-abelian connection &
Higgs field rigidity from the unipotent group `U_N(ℝ)`
(`CurvedHerglotzNonAbelianConnectionRigidity3D`) to the **positive Borel group `B_N^+(ℝ)`**
(upper-triangular matrices with arbitrary positive diagonal entries and non-constant determinant
`det G(x) = ∏ i, G(x)_{ii} > 0`) and its central solvable subgroup `ℝ_{>0} · U_N(ℝ)`
(`det G(x) = exp(N · u(x))`) on any `C²` simple Herglotz radial ball
`(B_R, g₀ = n(‖x‖)² |dx|²) ⊂ ℝ³`:

1. **Positive Borel group `B_N^+(ℝ)` algebra & closed-form inverse** (`IsBorelPosMatrix`,
   `IsUpperTriangularField`, `borelInv`, `borelInv_mul`, `mul_borelInv`, `borel_det_eq_prod`):
   explicit diagonal-unipotent factorization `G = D · U` with closed-form inverse
   `borelInv G = U⁻¹ · D⁻¹` and exact determinant `G.det = ∏ i, G i i > 0`.
2. **General Borel `B_N^+(ℝ)` exact closed-form parallel transport, unconditional uniqueness &
   exact non-abelian Abel–Liouville determinant formula** (`borelParallelTransport`,
   `borelParallelTransport_isSol`, `borelParallelTransport_unique`, `borelParallelTransport_det`):
   for ANY upper-triangular `(A, Φ)` (zero smallness, zero equal-diagonal hypothesis),
   `W(t) = Λ(t) · U_conj(t)` solves `W'(t) + M(t) W(t) = 0, W(0) = 1` uniquely and obeys
   `Matrix.det (W t) = Real.exp (-∫ s in 0..t, Matrix.trace (M s))`.
3. **General Borel diagonal & determinant-trace rigidity (global & outer-shell)**
   (`curved_herglotz_borel_diagonal_rigidity_3D`, `curved_herglotz_borel_det_trace_rigidity_3D`,
   `curved_herglotz_outerShell_borel_diagonal_rigidity_3D`):
   equal Borel scattering matrices recover ALL `N` diagonal Higgs fields `Φ_{ii}` uniquely and ALL
   `N` diagonal connections `A_{ii}` up to boundary-vanishing gradients `∇u_i`; even
   determinant-only scattering data recovers the trace Higgs field `∑ Φ_{ii}` and trace connection
   `∑ A_{ii}` up to a gradient!
4. **Nonlinear Borel `B_N^+(ℝ)` & central-extended `ℝ_{>0} · U_N(ℝ)` scattering rigidity
   relative to a reference pair with scalar diagonal (global & outer-shell), gauge-invariance &
   cloaking converses, and `quadIndex 1 10` witness**
   (`IsC1BorelGaugeOnBall`, `borel_gauge_invariance`, `curved_herglotz_nonlinear_borel_rigidity_3D`,
   `curved_herglotz_nonlinear_central_solvable_rigidity_3D`,
   `curved_herglotz_outerShell_nonlinear_borel_rigidity_3D`, `outerShell_borel_cloaking_converse`,
   `quadIndex_nonlinear_borel_rigidity_3D_example`):
   for any upper-triangular reference pair `(A₁, Φ₁)` whose diagonal entries are all equal
   (scalar diagonal, hypothesis `hdiag₁`; this is not rigidity between two arbitrary Borel pairs)
   and ANY arbitrary upper-triangular
   Borel `(A₂, Φ₂)` (possibly all distinct diagonals!), matching nonlinear Borel scattering
   matrices force exact gauge equivalence `A₂ = G⁻¹ dG + G⁻¹ A₁ G`, `Φ₂ = G⁻¹ Φ₁ G` for a global
   `C¹` positive Borel gauge `G : E3 → B_N^+(ℝ)` with `G|_{S²_R} = 1` and non-constant
   `det(G(x)) = exp(∑ u_i(x))`!
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology Real
open MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData
  MathlibExt.Analysis.Scattering.HerglotzBenndorfTravelTime
  MathlibExt.Analysis.Scattering.HerglotzRadialLengthLowerBound
  MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormXRayRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzJointDopplerXRayRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzNonAbelianConnectionRigidity3D

noncomputable section

namespace MathlibExt.Analysis.Scattering.CurvedHerglotzSolvableNonAbelianRigidity3D

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-! ## Section 1: Positive Borel Group `B_N^+(ℝ)` Algebra & Closed-Form Inverse -/

/-- A matrix `G : Matrix (Fin N) (Fin N) ℝ` belongs to the positive Borel group `B_N^+(ℝ)` if it
is upper-triangular with strictly positive diagonal entries. -/
def IsBorelPosMatrix {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  G.IsUpperTriangular ∧ ∀ i : Fin N, 0 < G i i

omit [CompleteSpace V] in
/-- Upper-triangular (Borel Lie algebra `b_N(ℝ)`) matrix connection + Higgs field on `S ⊆ V`:
all entries strictly below the diagonal vanish on `S`. -/
def IsUpperTriangularField {N : ℕ} (A : Fin N → Fin N → V → V)
    (Φ : Fin N → Fin N → V → ℝ) (S : Set V) : Prop :=
  ∀ x ∈ S, ∀ i j : Fin N, j.val < i.val → A i j x = 0 ∧ Φ i j x = 0

/-- Diagonal part `diag(G_{00}, …, G_{N-1,N-1})` of a matrix `G`. -/
def borelDiagPart {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun i => G i i

/-- Inverse diagonal part `diag(G_{00}⁻¹, …, G_{N-1,N-1}⁻¹)` of a matrix `G`. -/
def borelDiagInv {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun i => (G i i)⁻¹

/-- Unipotent factor `U = D⁻¹ * G` of a positive Borel matrix `G = D * U`. -/
def borelUnipotentPart {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  borelDiagInv G * G

/-- Explicit closed-form inverse `G⁻¹ = U⁻¹ * D⁻¹` of a positive Borel matrix `G ∈ B_N^+(ℝ)`. -/
def borelInv {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  unipotentInv (borelUnipotentPart G) * borelDiagInv G

/-- Strictly upper-triangular part of a matrix connection `A` (zeroing diagonal and below). -/
def strictUpperConn {N : ℕ} (A : Fin N → Fin N → V → V) (i j : Fin N) (x : V) : V :=
  if i < j then A i j x else 0

/-- Strictly upper-triangular part of a matrix Higgs field `Φ` (zeroing diagonal and below). -/
def strictUpperHiggs {N : ℕ} (Φ : Fin N → Fin N → V → ℝ) (i j : Fin N) (x : V) : ℝ :=
  if i < j then Φ i j x else 0

lemma isBorelPos_one {N : ℕ} : IsBorelPosMatrix (1 : Matrix (Fin N) (Fin N) ℝ) :=
  ⟨fun _ _ hij => Matrix.one_apply_ne (ne_of_gt hij),
   fun i => by simp⟩

lemma isBorelPos_diagonal {N : ℕ} {d : Fin N → ℝ} (hd : ∀ i : Fin N, 0 < d i) :
    IsBorelPosMatrix (Matrix.diagonal d) :=
  ⟨fun _ _ hij => Matrix.diagonal_apply_ne d (ne_of_gt hij),
   fun i => by simpa using hd i⟩

lemma isBorelPos_of_isUnipotent {N : ℕ} {U : Matrix (Fin N) (Fin N) ℝ} (hU : IsUnipotent U) :
    IsBorelPosMatrix U :=
  ⟨fun i j hij => hU.2 i j hij, fun i => by rw [hU.1 i]; exact zero_lt_one⟩

lemma borel_mul_diag {N : ℕ} {G₁ G₂ : Matrix (Fin N) (Fin N) ℝ}
    (h₁ : G₁.IsUpperTriangular) (h₂ : G₂.IsUpperTriangular) (i : Fin N) :
    (G₁ * G₂) i i = G₁ i i * G₂ i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro k _ hki
    rcases lt_or_gt_of_ne hki with hlt | hgt
    · rw [h₁ hlt, zero_mul]
    · rw [h₂ hgt, mul_zero]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

lemma isBorelPos_mul {N : ℕ} {G₁ G₂ : Matrix (Fin N) (Fin N) ℝ}
    (h₁ : IsBorelPosMatrix G₁) (h₂ : IsBorelPosMatrix G₂) :
    IsBorelPosMatrix (G₁ * G₂) := by
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hki : k < i
    · rw [h₁.1 hki, zero_mul]
    · push Not at hki
      rw [h₂.1 (lt_of_lt_of_le hij hki), mul_zero]
  · rw [borel_mul_diag h₁.1 h₂.1 i]
    exact mul_pos (h₁.2 i) (h₂.2 i)

lemma borelUnipotentPart_isUnipotent {N : ℕ} {G : Matrix (Fin N) (Fin N) ℝ}
    (hG : IsBorelPosMatrix G) : IsUnipotent (borelUnipotentPart G) := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · simp [borelUnipotentPart, borelDiagInv, Matrix.diagonal_mul, inv_mul_cancel₀ (hG.2 i).ne']
  · simp [borelUnipotentPart, borelDiagInv, Matrix.diagonal_mul, hG.1 hij]

theorem borelInv_mul {N : ℕ} {G : Matrix (Fin N) (Fin N) ℝ} (hG : IsBorelPosMatrix G) :
    borelInv G * G = 1 := by
  have hU : IsUnipotent (borelUnipotentPart G) := borelUnipotentPart_isUnipotent hG
  calc borelInv G * G
      = unipotentInv (borelUnipotentPart G) * (borelDiagInv G * G) := Matrix.mul_assoc _ _ _
    _ = unipotentInv (borelUnipotentPart G) * borelUnipotentPart G := rfl
    _ = 1 := unipotentInv_mul hU

theorem mul_borelInv {N : ℕ} {G : Matrix (Fin N) (Fin N) ℝ} (hG : IsBorelPosMatrix G) :
    G * borelInv G = 1 := by
  have hU : IsUnipotent (borelUnipotentPart G) := borelUnipotentPart_isUnipotent hG
  have hD : borelDiagPart G * borelDiagInv G = 1 := by
    ext i j
    simp only [borelDiagPart, borelDiagInv, Matrix.diagonal_mul_diagonal, Matrix.one_apply,
      Matrix.diagonal_apply]
    split_ifs with h
    · exact mul_inv_cancel₀ (hG.2 i).ne'
    · rfl
  have hGfac : G = borelDiagPart G * borelUnipotentPart G := by
    ext i j
    simp only [borelDiagPart, borelUnipotentPart, borelDiagInv, Matrix.diagonal_mul]
    rw [← mul_assoc, mul_inv_cancel₀ (hG.2 i).ne', one_mul]
  calc G * borelInv G
      = (borelDiagPart G * borelUnipotentPart G) *
          (unipotentInv (borelUnipotentPart G) * borelDiagInv G) := by rw [← hGfac]; rfl
    _ = borelDiagPart G *
          ((borelUnipotentPart G * unipotentInv (borelUnipotentPart G)) * borelDiagInv G) := by
          simp only [Matrix.mul_assoc]
    _ = borelDiagPart G * (1 * borelDiagInv G) := by rw [mul_unipotentInv hU]
    _ = borelDiagPart G * borelDiagInv G := by rw [Matrix.one_mul]
    _ = 1 := hD

theorem borelInv_isBorelPos {N : ℕ} {G : Matrix (Fin N) (Fin N) ℝ} (hG : IsBorelPosMatrix G) :
    IsBorelPosMatrix (borelInv G) :=
  isBorelPos_mul (isBorelPos_of_isUnipotent (unipotentInv_isUnipotent
    (borelUnipotentPart_isUnipotent hG)))
    (isBorelPos_diagonal fun i => inv_pos.2 (hG.2 i))

theorem borelInv_diag {N : ℕ} {G : Matrix (Fin N) (Fin N) ℝ} (hG : IsBorelPosMatrix G) (i : Fin N) :
    borelInv G i i = (G i i)⁻¹ := by
  have hUinv := unipotentInv_isUnipotent (borelUnipotentPart_isUnipotent hG)
  have hDinv : IsBorelPosMatrix (borelDiagInv G) :=
    isBorelPos_diagonal fun k : Fin N => inv_pos.2 (hG.2 k)
  rw [borelInv, borel_mul_diag (isBorelPos_of_isUnipotent hUinv).1 hDinv.1 i, hUinv.1 i, one_mul]
  simp [borelDiagInv]

theorem borelInv_one {N : ℕ} : borelInv (1 : Matrix (Fin N) (Fin N) ℝ) = 1 := by
  have hD : borelDiagInv (1 : Matrix (Fin N) (Fin N) ℝ) = 1 := by
    ext i j; simp [borelDiagInv, Matrix.diagonal_apply, Matrix.one_apply]
  have hU : borelUnipotentPart (1 : Matrix (Fin N) (Fin N) ℝ) = 1 := by
    rw [borelUnipotentPart, hD, Matrix.one_mul]
  rw [borelInv, hU, hD, unipotentInv_one, Matrix.one_mul]

/-- Exact determinant of any positive Borel matrix `G ∈ B_N^+(ℝ)`: `det G = ∏ i, G_{ii}`. -/
theorem borel_det_eq_prod {N : ℕ} {G : Matrix (Fin N) (Fin N) ℝ} (hG : IsBorelPosMatrix G) :
    G.det = ∏ i : Fin N, G i i :=
  Matrix.det_of_isUpperTriangular hG.1

theorem borel_det_pos {N : ℕ} {G : Matrix (Fin N) (Fin N) ℝ} (hG : IsBorelPosMatrix G) :
    0 < G.det := by
  rw [borel_det_eq_prod hG]
  exact Finset.prod_pos fun i _ => hG.2 i

/-! ## Section 2: General Borel `B_N^+(ℝ)` Exact Parallel Transport & Abel–Liouville Theorem -/

omit [CompleteSpace V] in
private lemma hasDerivAt_matrix_mul_b {N : ℕ}
    {A B : ℝ → Matrix (Fin N) (Fin N) ℝ} {A' B' : Matrix (Fin N) (Fin N) ℝ} {t : ℝ}
    (hA : ∀ i j : Fin N, HasDerivAt (fun s => A s i j) (A' i j) t)
    (hB : ∀ i j : Fin N, HasDerivAt (fun s => B s i j) (B' i j) t)
    (i j : Fin N) :
    HasDerivAt (fun s => (A s * B s) i j) ((A' * B t + A t * B') i j) t := by
  have h1 : HasDerivAt (fun s => ∑ k : Fin N, A s i k * B s k j)
      (∑ k : Fin N, (A' i k * B t k j + A t i k * B' k j)) t :=
    HasDerivAt.fun_sum fun k _ => (hA i k).mul (hB k j)
  convert h1 using 1
  · funext s; simp only [Matrix.mul_apply]
  · simp only [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib]

omit [CompleteSpace V] in
private lemma continuousOn_matrix_mul_b {N : ℕ}
    {A B : ℝ → Matrix (Fin N) (Fin N) ℝ} {s : Set ℝ}
    (hA : ∀ i j : Fin N, ContinuousOn (fun t => A t i j) s)
    (hB : ∀ i j : Fin N, ContinuousOn (fun t => B t i j) s)
    (i j : Fin N) :
    ContinuousOn (fun t => (A t * B t) i j) s := by
  have h1 : ContinuousOn (fun t => ∑ k : Fin N, A t i k * B t k j) s :=
    continuousOn_finsetSum Finset.univ fun k _ => (hA i k).mul (hB k j)
  exact h1.congr fun t _ => by simp only [Matrix.mul_apply]

omit [CompleteSpace V] in
/-- Integrated diagonal phase `θ_i(t) = ∫₀^t M_{ii}(s) ds` along curve `c`. -/
def borelDiagPhase {N : ℕ} (n : ℝ → ℝ) (A : Fin N → Fin N → V → V)
    (Φ : Fin N → Fin N → V → ℝ) {R : ℝ} {x y : V} (c : AdmissibleRadialCurve R x y)
    (i : Fin N) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, connHiggsMatrix n A Φ c.γ c.γ' s i i

omit [CompleteSpace V] in
/-- Diagonal integrating factor `Λ(t) = diag(exp(-θ_i(t)))`. -/
def borelDiagExp {N : ℕ} (n : ℝ → ℝ) (A : Fin N → Fin N → V → V)
    (Φ : Fin N → Fin N → V → ℝ) {R : ℝ} {x y : V} (c : AdmissibleRadialCurve R x y)
    (t : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun i => Real.exp (-(borelDiagPhase n A Φ c i t))

omit [CompleteSpace V] in
/-- Inverse diagonal integrating factor `Λ(t)⁻¹ = diag(exp(+θ_i(t)))`. -/
def borelDiagExpInv {N : ℕ} (n : ℝ → ℝ) (A : Fin N → Fin N → V → V)
    (Φ : Fin N → Fin N → V → ℝ) {R : ℝ} {x y : V} (c : AdmissibleRadialCurve R x y)
    (t : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun i => Real.exp (borelDiagPhase n A Φ c i t)

omit [CompleteSpace V] in
/-- Conjugated strictly upper-triangular transport generator `Ñ(t) = Λ(t)⁻¹ * N(t) * Λ(t)`,
with `(i, j)` entry `exp(θ_i(t) - θ_j(t)) * M_{ij}(t)` for `i < j`. -/
def borelConjStrictMat {N : ℕ} (n : ℝ → ℝ) (A : Fin N → Fin N → V → V)
    (Φ : Fin N → Fin N → V → ℝ) {R : ℝ} {x y : V} (c : AdmissibleRadialCurve R x y)
    (t : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j =>
    if i < j then
      Real.exp (borelDiagPhase n A Φ c i t - borelDiagPhase n A Φ c j t) *
        connHiggsMatrix n A Φ c.γ c.γ' t i j
    else 0

omit [CompleteSpace V] in
/-- Finite nilpotent Picard iteration for the conjugated unipotent factor `U_conj(t) ∈ U_N(ℝ)`. -/
def borelUnipotentPicard {N : ℕ} (n : ℝ → ℝ) (A : Fin N → Fin N → V → V)
    (Φ : Fin N → Fin N → V → ℝ) {R : ℝ} {x y : V} (c : AdmissibleRadialCurve R x y) :
    ℕ → ℝ → Matrix (Fin N) (Fin N) ℝ
  | 0, _ => 1
  | k + 1, t =>
      Matrix.of fun i j =>
        (1 : Matrix (Fin N) (Fin N) ℝ) i j -
          ∫ s in (0 : ℝ)..t, (borelConjStrictMat n A Φ c s * borelUnipotentPicard n A Φ c k s) i j

omit [CompleteSpace V] in
/-- **Exact closed-form positive Borel `B_N^+(ℝ)` parallel-transport fundamental matrix**
`W(t) = Λ(t) * U_conj(t)` solving `W'(t) + M(t) W(t) = 0`, `W(0) = 1` for ANY upper-triangular
`(A, Φ)` along `c` (zero smallness, zero equal-diagonal assumption!). -/
def borelParallelTransport {N : ℕ} (n : ℝ → ℝ) (A : Fin N → Fin N → V → V)
    (Φ : Fin N → Fin N → V → ℝ) {R : ℝ} {x y : V} (c : AdmissibleRadialCurve R x y)
    (t : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  borelDiagExp n A Φ c t * borelUnipotentPicard n A Φ c N t

omit [CompleteSpace V] in
private lemma borelDiagPhase_cont {N : ℕ} {n : ℝ → ℝ} {R : ℝ} {x y : V}
    {A : Fin N → Fin N → V → V} {Φ : Fin N → Fin N → V → ℝ}
    {c : AdmissibleRadialCurve R x y}
    (hM_c : ∀ i j : Fin N, ContinuousOn (fun t => connHiggsMatrix n A Φ c.γ c.γ' t i j)
      (Icc 0 1)) (i : Fin N) :
    ContinuousOn (borelDiagPhase n A Φ c i) (Icc 0 1) := by
  have hint : IntervalIntegrable (fun s => connHiggsMatrix n A Φ c.γ c.γ' s i i) volume 0 1 :=
    (hM_c i i).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hprim := intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
  rwa [uIcc_of_le zero_le_one] at hprim

omit [CompleteSpace V] in
private lemma borelDiagPhase_hasDerivAt {N : ℕ} {n : ℝ → ℝ} {R : ℝ} {x y : V}
    {A : Fin N → Fin N → V → V} {Φ : Fin N → Fin N → V → ℝ}
    {c : AdmissibleRadialCurve R x y}
    (hM_c : ∀ i j : Fin N, ContinuousOn (fun t => connHiggsMatrix n A Φ c.γ c.γ' t i j)
      (Icc 0 1)) (i : Fin N) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (borelDiagPhase n A Φ c i) (connHiggsMatrix n A Φ c.γ c.γ' t i i) t := by
  have hint : IntervalIntegrable (fun s => connHiggsMatrix n A Φ c.γ c.γ' s i i) volume 0 t :=
    ((hM_c i i).mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc (μ := volume) ht.1.le
  have hsm : StronglyMeasurableAtFilter
      (fun s => connHiggsMatrix n A Φ c.γ c.γ' s i i) (𝓝 t) volume :=
    ((hM_c i i).mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht
  have hca : ContinuousAt (fun s => connHiggsMatrix n A Φ c.γ c.γ' s i i) t :=
    (hM_c i i).continuousAt (Icc_mem_nhds ht.1 ht.2)
  exact intervalIntegral.integral_hasDerivAt_right hint hsm hca

omit [CompleteSpace V] in
private lemma borelConjStrictMat_cont {N : ℕ} {n : ℝ → ℝ} {R : ℝ} {x y : V}
    {A : Fin N → Fin N → V → V} {Φ : Fin N → Fin N → V → ℝ}
    {c : AdmissibleRadialCurve R x y}
    (hM_c : ∀ i j : Fin N, ContinuousOn (fun t => connHiggsMatrix n A Φ c.γ c.γ' t i j)
      (Icc 0 1)) :
    ∀ i j : Fin N, ContinuousOn (fun t => borelConjStrictMat n A Φ c t i j) (Icc 0 1) := by
  intro i j
  by_cases hij : i < j
  · have h1 := (Real.continuous_exp.comp_continuousOn
      ((borelDiagPhase_cont hM_c i).sub (borelDiagPhase_cont hM_c j))).mul (hM_c i j)
    exact h1.congr fun t _ => by simp [borelConjStrictMat, hij]
  · exact (continuousOn_const (c := (0 : ℝ))).congr fun t _ => by
      simp [borelConjStrictMat, hij]

omit [CompleteSpace V] in
private lemma borelConjStrictMat_strictUpper {N : ℕ} (n : ℝ → ℝ) (A : Fin N → Fin N → V → V)
    (Φ : Fin N → Fin N → V → ℝ) {R : ℝ} {x y : V} (c : AdmissibleRadialCurve R x y) (t : ℝ) :
    IsStrictlyUpperTriangular (borelConjStrictMat n A Φ c t) := by
  intro i j hij
  have hnot : ¬(i < j) := not_lt.2 (Fin.le_def.2 hij)
  simp [borelConjStrictMat, hnot]

omit [CompleteSpace V] in
private lemma borelUnipotentPicard_cont {N : ℕ} {n : ℝ → ℝ} {R : ℝ} {x y : V}
    {A : Fin N → Fin N → V → V} {Φ : Fin N → Fin N → V → ℝ}
    {c : AdmissibleRadialCurve R x y}
    (hM_c : ∀ i j : Fin N, ContinuousOn (fun t => connHiggsMatrix n A Φ c.γ c.γ' t i j)
      (Icc 0 1)) :
    ∀ k : ℕ, ∀ i j : Fin N,
      ContinuousOn (fun t => borelUnipotentPicard n A Φ c k t i j) (Icc 0 1) := by
  intro k
  induction k with
  | zero => intro _ _; exact continuousOn_const
  | succ k ih =>
    intro i j
    have hprod_c := continuousOn_matrix_mul_b (borelConjStrictMat_cont hM_c) ih i j
    have hint : IntervalIntegrable
        (fun s => (borelConjStrictMat n A Φ c s * borelUnipotentPicard n A Φ c k s) i j)
        volume 0 1 := hprod_c.intervalIntegrable_of_Icc (μ := volume) zero_le_one
    have hprim := intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
    rw [uIcc_of_le zero_le_one] at hprim
    exact (continuousOn_const.sub hprim).congr fun t _ => rfl

omit [CompleteSpace V] in
private lemma borelUnipotentPicard_isUnipotent {N : ℕ} (n : ℝ → ℝ) (A : Fin N → Fin N → V → V)
    (Φ : Fin N → Fin N → V → ℝ) {R : ℝ} {x y : V} (c : AdmissibleRadialCurve R x y) :
    ∀ k : ℕ, ∀ t ∈ Icc (0 : ℝ) 1, IsUnipotent (borelUnipotentPicard n A Φ c k t) := by
  intro k
  induction k with
  | zero => intro _ _; exact isUnipotent_one
  | succ k ih =>
    intro t ht
    have hprod0 : ∀ i j : Fin N, j.val ≤ i.val → ∀ s ∈ uIcc (0 : ℝ) t,
        (borelConjStrictMat n A Φ c s * borelUnipotentPicard n A Φ c k s) i j = 0 := by
      intro i j hij s hs
      rw [uIcc_of_le ht.1] at hs
      have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun m _ => ?_
      by_cases hmi : m.val ≤ i.val
      · rw [borelConjStrictMat_strictUpper n A Φ c s i m hmi, zero_mul]
      · push Not at hmi
        rw [(ih s hsI).2 m j (by omega), mul_zero]
    constructor
    · intro i
      simp only [borelUnipotentPicard, Matrix.of_apply, Matrix.one_apply_eq]
      have h0 : ∫ s in (0 : ℝ)..t,
          (borelConjStrictMat n A Φ c s * borelUnipotentPicard n A Φ c k s) i i =
          ∫ _ in (0 : ℝ)..t, (0 : ℝ) :=
        intervalIntegral.integral_congr fun s hs => hprod0 i i le_rfl s hs
      rw [h0, intervalIntegral.integral_zero, sub_zero]
    · intro i j hij
      simp only [borelUnipotentPicard, Matrix.of_apply]
      rw [Matrix.one_apply, ite_eq_right (fun h => by subst h; exact lt_irrefl _ hij)]
      have h0 : ∫ s in (0 : ℝ)..t,
          (borelConjStrictMat n A Φ c s * borelUnipotentPicard n A Φ c k s) i j =
          ∫ _ in (0 : ℝ)..t, (0 : ℝ) :=
        intervalIntegral.integral_congr fun s hs => hprod0 i j hij.le s hs
      rw [h0, intervalIntegral.integral_zero, sub_zero]

omit [CompleteSpace V] in
private lemma borelUnipotentPicard_diff_zero {N : ℕ} (n : ℝ → ℝ) (A : Fin N → Fin N → V → V)
    (Φ : Fin N → Fin N → V → ℝ) {R : ℝ} {x y : V} (c : AdmissibleRadialCurve R x y) :
    ∀ k : ℕ, ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j : Fin N, j.val < i.val + k + 1 →
      borelUnipotentPicard n A Φ c (k + 1) t i j = borelUnipotentPicard n A Φ c k t i j := by
  intro k
  induction k with
  | zero =>
    intro t ht i j hij
    have hij' : j.val ≤ i.val := by omega
    have hu0 := borelUnipotentPicard_isUnipotent n A Φ c 0 t ht
    have hu1 := borelUnipotentPicard_isUnipotent n A Φ c 1 t ht
    rcases eq_or_lt_of_le hij' with heq | hlt
    · have : i = j := Fin.ext heq.symm; subst this; rw [hu1.1, hu0.1]
    · rw [hu1.2 i j hlt, hu0.2 i j hlt]
  | succ k ih =>
    intro t ht i j hij
    conv_lhs => rw [borelUnipotentPicard]
    conv_rhs => rw [borelUnipotentPicard]
    simp only [Matrix.of_apply]
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht.1] at hs
    have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
    simp only [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hmi : m.val ≤ i.val
    · rw [borelConjStrictMat_strictUpper n A Φ c s i m hmi, zero_mul, zero_mul]
    · push Not at hmi
      rw [ih s hsI m j (by omega)]

omit [CompleteSpace V] in
/-- `borelParallelTransport` takes values strictly in `B_N^+(ℝ)` on `[0, 1]`. -/
theorem borelParallelTransport_isBorelPos {N : ℕ} (n : ℝ → ℝ) (A : Fin N → Fin N → V → V)
    (Φ : Fin N → Fin N → V → ℝ) {R : ℝ} {x y : V} (c : AdmissibleRadialCurve R x y)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsBorelPosMatrix (borelParallelTransport n A Φ c t) :=
  isBorelPos_mul
    (isBorelPos_diagonal fun _ => Real.exp_pos _)
    (isBorelPos_of_isUnipotent (borelUnipotentPicard_isUnipotent n A Φ c N t ht))

omit [CompleteSpace V] in
/-- Exact closed-form diagonal entries of `borelParallelTransport`:
`W(t)_{ii} = exp(-∫₀^t M_{ii}(s) ds)`. -/
theorem borelParallelTransport_diag {N : ℕ} (n : ℝ → ℝ) (A : Fin N → Fin N → V → V)
    (Φ : Fin N → Fin N → V → ℝ) {R : ℝ} {x y : V} (c : AdmissibleRadialCurve R x y)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (i : Fin N) :
    borelParallelTransport n A Φ c t i i = Real.exp (-(borelDiagPhase n A Φ c i t)) := by
  have hU := borelUnipotentPicard_isUnipotent n A Φ c N t ht
  simp [borelParallelTransport, borelDiagExp, Matrix.diagonal_mul, hU.1 i]

omit [CompleteSpace V] in
/-- **Exact unconditional existence of general positive Borel `B_N^+(ℝ)` parallel transport**
for ANY upper-triangular continuous `(A, Φ)` along `c` (zero smallness, zero equal-diagonal
hypothesis!). -/
theorem borelParallelTransport_isSol {N : ℕ} {n : ℝ → ℝ} {R : ℝ} {x y : V}
    {A : Fin N → Fin N → V → V} {Φ : Fin N → Fin N → V → ℝ}
    {c : AdmissibleRadialCurve R x y}
    (hM_c : ∀ i j : Fin N, ContinuousOn (fun t => connHiggsMatrix n A Φ c.γ c.γ' t i j)
      (Icc 0 1))
    (hM_u : ∀ t ∈ Icc (0 : ℝ) 1, (connHiggsMatrix n A Φ c.γ c.γ' t).IsUpperTriangular) :
    IsParallelTransportSol n A Φ c (borelParallelTransport n A Φ c) := by
  have hfix : ∀ t ∈ Icc (0 : ℝ) 1,
      borelUnipotentPicard n A Φ c (N + 1) t = borelUnipotentPicard n A Φ c N t := fun t ht => by
    ext i j; exact borelUnipotentPicard_diff_zero n A Φ c N t ht i j (by omega)
  have hΛ_c : ∀ i j : Fin N, ContinuousOn (fun t => borelDiagExp n A Φ c t i j) (Icc 0 1) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      exact (Real.continuous_exp.comp_continuousOn (borelDiagPhase_cont hM_c i).neg).congr
        fun t _ => by simp [borelDiagExp]
    · exact (continuousOn_const (c := (0 : ℝ))).congr fun t _ => by
        simp [borelDiagExp, Matrix.diagonal_apply_ne _ hij]
  have hU_c := borelUnipotentPicard_cont hM_c N
  refine ⟨fun i j => continuousOn_matrix_mul_b hΛ_c hU_c i j, ?_, ?_⟩
  · intro i j t ht
    have hΛ_d : ∀ a b : Fin N, HasDerivAt (fun s => borelDiagExp n A Φ c s a b)
        ((-(Matrix.diagonal fun k => connHiggsMatrix n A Φ c.γ c.γ' t k k) *
          borelDiagExp n A Φ c t) a b) t := by
      intro a b
      by_cases hab : a = b
      · subst hab
        have h1 := ((borelDiagPhase_hasDerivAt hM_c a ht).neg).exp
        have hfeq : (fun s => borelDiagExp n A Φ c s a a) =
            fun s => Real.exp (-(borelDiagPhase n A Φ c a s)) := by
          funext s; simp [borelDiagExp]
        rw [hfeq]
        refine h1.congr_deriv ?_
        simp [borelDiagExp]; ring
      · have hfeq : (fun s => borelDiagExp n A Φ c s a b) = fun _ => 0 := by
          funext s; simp [borelDiagExp, Matrix.diagonal_apply_ne _ hab]
        rw [hfeq]
        simpa [borelDiagExp, Matrix.diagonal_mul, Matrix.diagonal_apply_ne _ hab] using
          hasDerivAt_const t (0 : ℝ)
    have hU_d : ∀ a b : Fin N, HasDerivAt (fun s => borelUnipotentPicard n A Φ c N s a b)
        ((-(borelConjStrictMat n A Φ c t * borelUnipotentPicard n A Φ c N t)) a b) t := by
      intro a b
      have hprod_c := continuousOn_matrix_mul_b (borelConjStrictMat_cont hM_c) hU_c a b
      have hint : IntervalIntegrable
          (fun s => (borelConjStrictMat n A Φ c s * borelUnipotentPicard n A Φ c N s) a b)
          volume 0 t :=
        (hprod_c.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc
          (μ := volume) ht.1.le
      have hsm : StronglyMeasurableAtFilter
          (fun s => (borelConjStrictMat n A Φ c s * borelUnipotentPicard n A Φ c N s) a b)
          (𝓝 t) volume :=
        (hprod_c.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht
      have hca : ContinuousAt
          (fun s => (borelConjStrictMat n A Φ c s * borelUnipotentPicard n A Φ c N s) a b) t :=
        hprod_c.continuousAt (Icc_mem_nhds ht.1 ht.2)
      have hd_int := intervalIntegral.integral_hasDerivAt_right hint hsm hca
      have hd_sub := (hasDerivAt_const t ((1 : Matrix (Fin N) (Fin N) ℝ) a b)).sub hd_int
      rw [zero_sub] at hd_sub
      refine hd_sub.congr_of_eventuallyEq ?_
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
      exact (congr_fun (congr_fun (hfix s hs) a) b).symm
    have hmul := hasDerivAt_matrix_mul_b hΛ_d hU_d i j
    refine hmul.congr_deriv ?_
    have hdecomp : Matrix.diagonal (fun k => connHiggsMatrix n A Φ c.γ c.γ' t k k) *
          borelDiagExp n A Φ c t +
        borelDiagExp n A Φ c t * borelConjStrictMat n A Φ c t =
        connHiggsMatrix n A Φ c.γ c.γ' t * borelDiagExp n A Φ c t := by
      ext a b
      simp only [Matrix.add_apply, borelDiagExp, borelConjStrictMat, Matrix.diagonal_mul,
        Matrix.mul_diagonal, Matrix.of_apply]
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · rw [Matrix.diagonal_apply_ne _ (ne_of_lt hlt), zero_mul, zero_add, ite_eq_left hlt]
        have hexp : Real.exp (-(borelDiagPhase n A Φ c a t)) *
            Real.exp (borelDiagPhase n A Φ c a t - borelDiagPhase n A Φ c b t) =
            Real.exp (-(borelDiagPhase n A Φ c b t)) := by
          rw [← Real.exp_add]; congr 1; ring
        calc Real.exp (-(borelDiagPhase n A Φ c a t)) *
              (Real.exp (borelDiagPhase n A Φ c a t - borelDiagPhase n A Φ c b t) *
                connHiggsMatrix n A Φ c.γ c.γ' t a b)
            = (Real.exp (-(borelDiagPhase n A Φ c a t)) *
                Real.exp (borelDiagPhase n A Φ c a t - borelDiagPhase n A Φ c b t)) *
                connHiggsMatrix n A Φ c.γ c.γ' t a b := by ring
          _ = connHiggsMatrix n A Φ c.γ c.γ' t a b *
                Real.exp (-(borelDiagPhase n A Φ c b t)) := by rw [hexp]; ring
      · simp
      · rw [Matrix.diagonal_apply_ne _ (ne_of_gt hgt), zero_mul, zero_add,
          ite_eq_right (not_lt.2 hgt.le), mul_zero,
          hM_u t (Ioo_subset_Icc_self ht) hgt, zero_mul]
    have hmat :
        (-(Matrix.diagonal fun k => connHiggsMatrix n A Φ c.γ c.γ' t k k) *
            borelDiagExp n A Φ c t) * borelUnipotentPicard n A Φ c N t +
          borelDiagExp n A Φ c t *
            (-(borelConjStrictMat n A Φ c t * borelUnipotentPicard n A Φ c N t)) =
        -(connHiggsMatrix n A Φ c.γ c.γ' t * borelParallelTransport n A Φ c t) := by
      dsimp only [borelParallelTransport]
      calc (-(Matrix.diagonal fun k => connHiggsMatrix n A Φ c.γ c.γ' t k k) *
              borelDiagExp n A Φ c t) * borelUnipotentPicard n A Φ c N t +
            borelDiagExp n A Φ c t *
              (-(borelConjStrictMat n A Φ c t * borelUnipotentPicard n A Φ c N t))
          = -((Matrix.diagonal (fun k => connHiggsMatrix n A Φ c.γ c.γ' t k k) *
                borelDiagExp n A Φ c t +
              borelDiagExp n A Φ c t * borelConjStrictMat n A Φ c t) *
              borelUnipotentPicard n A Φ c N t) := by
              simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.add_mul, Matrix.mul_assoc]
              abel
        _ = -(connHiggsMatrix n A Φ c.γ c.γ' t *
              (borelDiagExp n A Φ c t * borelUnipotentPicard n A Φ c N t)) := by
              rw [hdecomp, Matrix.mul_assoc]
    exact congr_fun (congr_fun hmat i) j
  · dsimp only [borelParallelTransport]
    have hΛ0 : borelDiagExp n A Φ c 0 = 1 := by
      ext i j; simp [borelDiagExp, borelDiagPhase, Matrix.diagonal_apply, Matrix.one_apply]
    have hU0 : borelUnipotentPicard n A Φ c N 0 = 1 := by
      rw [← hfix 0 ⟨le_rfl, zero_le_one⟩]
      ext i j; simp [borelUnipotentPicard]
    rw [hΛ0, hU0, Matrix.one_mul]

omit [CompleteSpace V] in
/-- **Exact unconditional uniqueness of general Borel `B_N^+(ℝ)` parallel transport** on `[0, 1]`
(diagonal integrating factor `Z = Λ⁻¹ * Y` + downward row induction — zero Gronwall!). -/
theorem borelParallelTransport_unique {N : ℕ} {n : ℝ → ℝ} {R : ℝ} {x y : V}
    {A : Fin N → Fin N → V → V} {Φ : Fin N → Fin N → V → ℝ}
    {c : AdmissibleRadialCurve R x y}
    (hM_c : ∀ i j : Fin N, ContinuousOn (fun t => connHiggsMatrix n A Φ c.γ c.γ' t i j)
      (Icc 0 1))
    (hM_u : ∀ t ∈ Icc (0 : ℝ) 1, (connHiggsMatrix n A Φ c.γ c.γ' t).IsUpperTriangular)
    {Y : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (hY : IsParallelTransportSol n A Φ c Y)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Y t = borelParallelTransport n A Φ c t := by
  let W := borelParallelTransport n A Φ c
  have hW : IsParallelTransportSol n A Φ c W := borelParallelTransport_isSol hM_c hM_u
  let Z : ℝ → Matrix (Fin N) (Fin N) ℝ := fun s => borelDiagExpInv n A Φ c s * (Y s - W s)
  have hΛinv_c : ∀ i j : Fin N,
      ContinuousOn (fun s => borelDiagExpInv n A Φ c s i j) (Icc 0 1) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      exact (Real.continuous_exp.comp_continuousOn (borelDiagPhase_cont hM_c i)).congr
        fun s _ => by simp [borelDiagExpInv]
    · exact (continuousOn_const (c := (0 : ℝ))).congr fun s _ => by
        simp [borelDiagExpInv, Matrix.diagonal_apply_ne _ hij]
  have hZ_c : ∀ i j : Fin N, ContinuousOn (fun s => Z s i j) (Icc 0 1) :=
    fun i j => continuousOn_matrix_mul_b hΛinv_c (fun a b => (hY.1 a b).sub (hW.1 a b)) i j
  have hZ0 : Z 0 = 0 := by simp [Z, hY.2.2, hW.2.2]
  have hZ_d : ∀ i j : Fin N, ∀ r ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun s => Z s i j) (-(borelConjStrictMat n A Φ c r * Z r) i j) r := by
    intro i j r hr
    have hΛinv_d : ∀ a b : Fin N, HasDerivAt (fun s => borelDiagExpInv n A Φ c s a b)
        ((Matrix.diagonal (fun k => connHiggsMatrix n A Φ c.γ c.γ' r k k) *
          borelDiagExpInv n A Φ c r) a b) r := by
      intro a b
      by_cases hab : a = b
      · subst hab
        have h1 := (borelDiagPhase_hasDerivAt hM_c a hr).exp
        have hfeq : (fun s => borelDiagExpInv n A Φ c s a a) =
            fun s => Real.exp (borelDiagPhase n A Φ c a s) := by
          funext s; simp [borelDiagExpInv]
        rw [hfeq]
        refine h1.congr_deriv ?_
        simp [borelDiagExpInv]; ring
      · have hfeq : (fun s => borelDiagExpInv n A Φ c s a b) = fun _ => 0 := by
          funext s; simp [borelDiagExpInv, Matrix.diagonal_apply_ne _ hab]
        rw [hfeq]
        simpa [borelDiagExpInv, Matrix.diagonal_mul, Matrix.diagonal_apply_ne _ hab] using
          hasDerivAt_const r (0 : ℝ)
    have hdiff_d : ∀ a b : Fin N, HasDerivAt (fun s => (Y s - W s) a b)
        ((-(connHiggsMatrix n A Φ c.γ c.γ' r * (Y r - W r))) a b) r := by
      intro a b
      have h1 := (hY.2.1 a b r hr).sub (hW.2.1 a b r hr)
      refine h1.congr_deriv ?_
      have hmat : -(connHiggsMatrix n A Φ c.γ c.γ' r * Y r) -
          -(connHiggsMatrix n A Φ c.γ c.γ' r * W r) =
          -(connHiggsMatrix n A Φ c.γ c.γ' r * (Y r - W r)) := by
        rw [Matrix.mul_sub]; abel
      exact congr_fun (congr_fun hmat a) b
    have hmul := hasDerivAt_matrix_mul_b hΛinv_d hdiff_d i j
    refine hmul.congr_deriv ?_
    have hconj : Matrix.diagonal (fun k => connHiggsMatrix n A Φ c.γ c.γ' r k k) *
          borelDiagExpInv n A Φ c r -
        borelDiagExpInv n A Φ c r * connHiggsMatrix n A Φ c.γ c.γ' r =
        -(borelConjStrictMat n A Φ c r * borelDiagExpInv n A Φ c r) := by
      ext a b
      simp only [Matrix.sub_apply, Matrix.neg_apply, borelDiagExpInv, borelConjStrictMat,
        Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply]
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · rw [Matrix.diagonal_apply_ne _ (ne_of_lt hlt), zero_mul, zero_sub, ite_eq_left hlt]
        have hexp : Real.exp (borelDiagPhase n A Φ c a r - borelDiagPhase n A Φ c b r) *
            Real.exp (borelDiagPhase n A Φ c b r) = Real.exp (borelDiagPhase n A Φ c a r) := by
          rw [← Real.exp_add]; congr 1; ring
        calc -(Real.exp (borelDiagPhase n A Φ c a r) * connHiggsMatrix n A Φ c.γ c.γ' r a b)
            = -(Real.exp (borelDiagPhase n A Φ c a r - borelDiagPhase n A Φ c b r) *
                Real.exp (borelDiagPhase n A Φ c b r) *
                connHiggsMatrix n A Φ c.γ c.γ' r a b) := by rw [hexp]
          _ = -(Real.exp (borelDiagPhase n A Φ c a r - borelDiagPhase n A Φ c b r) *
                connHiggsMatrix n A Φ c.γ c.γ' r a b *
                Real.exp (borelDiagPhase n A Φ c b r)) := by ring
      · simp; ring
      · rw [Matrix.diagonal_apply_ne _ (ne_of_gt hgt), zero_mul, zero_sub,
          ite_eq_right (not_lt.2 hgt.le), zero_mul,
          hM_u r (Ioo_subset_Icc_self hr) hgt, mul_zero, neg_zero]
    have hmat :
        (Matrix.diagonal (fun k => connHiggsMatrix n A Φ c.γ c.γ' r k k) *
            borelDiagExpInv n A Φ c r) * (Y r - W r) +
          borelDiagExpInv n A Φ c r *
            (-(connHiggsMatrix n A Φ c.γ c.γ' r * (Y r - W r))) =
        -(borelConjStrictMat n A Φ c r * Z r) := by
      dsimp only [Z]
      calc (Matrix.diagonal (fun k => connHiggsMatrix n A Φ c.γ c.γ' r k k) *
              borelDiagExpInv n A Φ c r) * (Y r - W r) +
            borelDiagExpInv n A Φ c r *
              (-(connHiggsMatrix n A Φ c.γ c.γ' r * (Y r - W r)))
          = (Matrix.diagonal (fun k => connHiggsMatrix n A Φ c.γ c.γ' r k k) *
              borelDiagExpInv n A Φ c r -
            borelDiagExpInv n A Φ c r * connHiggsMatrix n A Φ c.γ c.γ' r) * (Y r - W r) := by
              rw [Matrix.sub_mul, Matrix.mul_neg,
                Matrix.mul_assoc (borelDiagExpInv n A Φ c r), ← sub_eq_add_neg]
        _ = -(borelConjStrictMat n A Φ c r * (borelDiagExpInv n A Φ c r * (Y r - W r))) := by
              rw [hconj, Matrix.neg_mul, Matrix.mul_assoc]
    exact congr_fun (congr_fun hmat i) j
  have hrow : ∀ d : ℕ, ∀ i j : Fin N, N ≤ i.val + d → ∀ s ∈ Icc (0 : ℝ) 1, Z s i j = 0 := by
    intro d
    induction d with
    | zero => intro i _ hi; omega
    | succ d ih =>
      intro i j hi s hs
      have hderiv0 : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun z => Z z i j) 0 r := by
        intro r hr
        refine (hZ_d i j r hr).congr_deriv ?_
        rw [Matrix.mul_apply]
        have hs0 : ∑ k : Fin N, borelConjStrictMat n A Φ c r i k * Z r k j = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          by_cases hki : k.val ≤ i.val
          · rw [borelConjStrictMat_strictUpper n A Φ c r i k hki, zero_mul]
          · push Not at hki
            rw [ih k j (by omega) r (Ioo_subset_Icc_self hr), mul_zero]
        rw [hs0, neg_zero]
      rcases eq_or_lt_of_le hs.1 with rfl | hs0
      · simp [hZ0]
      · obtain ⟨ξ, -, hslope⟩ := exists_hasDerivAt_eq_slope (fun z => Z z i j) (fun _ => 0) hs0
          ((hZ_c i j).mono (Icc_subset_Icc_right hs.2))
          (fun r hr => hderiv0 r ⟨hr.1, hr.2.trans_le hs.2⟩)
        rw [show Z 0 i j = 0 by simp [hZ0], sub_zero, sub_zero, eq_comm, div_eq_zero_iff] at hslope
        exact hslope.resolve_right hs0.ne'
  have hZt0 : Z t = 0 := by ext i j; exact hrow N i j (by omega) t ht
  have hΛΛinv : borelDiagExp n A Φ c t * borelDiagExpInv n A Φ c t = 1 := by
    ext i j
    simp only [borelDiagExp, borelDiagExpInv, Matrix.diagonal_mul_diagonal, Matrix.one_apply,
      Matrix.diagonal_apply]
    split_ifs with h
    · rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    · rfl
  have hsub0 : Y t - W t = 0 := by
    calc Y t - W t = 1 * (Y t - W t) := (Matrix.one_mul _).symm
      _ = (borelDiagExp n A Φ c t * borelDiagExpInv n A Φ c t) * (Y t - W t) := by rw [hΛΛinv]
      _ = borelDiagExp n A Φ c t * Z t := Matrix.mul_assoc _ _ _
      _ = 0 := by rw [hZt0, Matrix.mul_zero]
  exact sub_eq_zero.1 hsub0

private lemma intervalIntegral_finset_sum_b {ι : Type*} {a b : ℝ}
    (s : Finset ι) {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  have hint_sum : ∀ t : Finset ι, (∀ i ∈ t, IntervalIntegrable (f i) volume a b) →
      IntervalIntegrable (fun x => ∑ i ∈ t, f i x) volume a b := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _
      simp
    | insert k t hk ih =>
      intro ht
      have hsum : (fun x => ∑ i ∈ insert k t, f i x) = fun x => f k x + ∑ i ∈ t, f i x := by
        funext x; exact Finset.sum_insert hk
      rw [hsum]
      exact (ht k (Finset.mem_insert_self k t)).add
        (ih fun i hi => ht i (Finset.mem_insert_of_mem hi))
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hfun : (fun x => ∑ i ∈ insert j s, f i x) = fun x => f j x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert hj
    rw [hfun, intervalIntegral.integral_add (hf j (Finset.mem_insert_self j s))
        (hint_sum s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert hj]

omit [CompleteSpace V] in
/-- **Exact Non-Abelian Abel–Liouville Determinant Theorem** for ANY positive Borel `B_N^+(ℝ)`
parallel-transport solution along ANY curve `c`:
`det(W(t)) = exp(-∫₀^t trace(M(s)) ds)`! -/
theorem borelParallelTransport_det {N : ℕ} {n : ℝ → ℝ} {R : ℝ} {x y : V}
    {A : Fin N → Fin N → V → V} {Φ : Fin N → Fin N → V → ℝ}
    {c : AdmissibleRadialCurve R x y}
    (hM_c : ∀ i j : Fin N, ContinuousOn (fun t => connHiggsMatrix n A Φ c.γ c.γ' t i j)
      (Icc 0 1))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (borelParallelTransport n A Φ c t).det =
      Real.exp (-(∫ s in (0 : ℝ)..t, Matrix.trace (connHiggsMatrix n A Φ c.γ c.γ' s))) := by
  rw [borel_det_eq_prod (borelParallelTransport_isBorelPos n A Φ c ht)]
  have hdiag : (∏ i : Fin N, borelParallelTransport n A Φ c t i i) =
      ∏ i : Fin N, Real.exp (-(borelDiagPhase n A Φ c i t)) :=
    Finset.prod_congr rfl fun i _ => borelParallelTransport_diag n A Φ c ht i
  rw [hdiag, ← Real.exp_sum]
  congr 1
  rw [Finset.sum_neg_distrib]
  congr 1
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      IntervalIntegrable (fun s => connHiggsMatrix n A Φ c.γ c.γ' s i i) volume 0 t :=
    fun i _ => ((hM_c i i).mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc
      (μ := volume) ht.1
  dsimp only [borelDiagPhase]
  rw [← intervalIntegral_finset_sum_b Finset.univ hint]
  rfl

omit [CompleteSpace V] in
/-- Exact central-unipotent decoupling: whenever `(A, Φ)` is upper-triangular with equal diagonals
`A i i = a` and `Φ i i = φ` along `c`, `borelParallelTransport` factors identically as
`exp(-θ(t)) • unipotentParallelTransport n (strictUpperConn A) (strictUpperHiggs Φ) c t`. -/
theorem borelParallelTransport_eq_central_smul_unipotent {N : ℕ} {n : ℝ → ℝ} {R : ℝ} {x y : V}
    {A : Fin N → Fin N → V → V} {Φ : Fin N → Fin N → V → ℝ}
    {a : V → V} {φ : V → ℝ} {c : AdmissibleRadialCurve R x y}
    (hM_c : ∀ i j : Fin N, ContinuousOn (fun t => connHiggsMatrix n A Φ c.γ c.γ' t i j)
      (Icc 0 1))
    (hM_u : ∀ t ∈ Icc (0 : ℝ) 1, (connHiggsMatrix n A Φ c.γ c.γ' t).IsUpperTriangular)
    (hdiag : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i : Fin N,
      A i i (c.γ t) = a (c.γ t) ∧ Φ i i (c.γ t) = φ (c.γ t))
    (hθ_c : ContinuousOn (fun t => inner ℝ (a (c.γ t)) (c.γ' t) +
      φ (c.γ t) * n ‖c.γ t‖ * ‖c.γ' t‖) (Icc 0 1))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    borelParallelTransport n A Φ c t =
      Real.exp (-(∫ s in (0 : ℝ)..t,
        inner ℝ (a (c.γ s)) (c.γ' s) + φ (c.γ s) * n ‖c.γ s‖ * ‖c.γ' s‖)) •
        unipotentParallelTransport n (strictUpperConn A) (strictUpperHiggs Φ) c t := by
  let fθ : ℝ → ℝ := fun s => inner ℝ (a (c.γ s)) (c.γ' s) + φ (c.γ s) * n ‖c.γ s‖ * ‖c.γ' s‖
  let θ : ℝ → ℝ := fun s => ∫ r in (0 : ℝ)..s, fθ r
  let U := unipotentParallelTransport n (strictUpperConn A) (strictUpperHiggs Φ) c
  let Y : ℝ → Matrix (Fin N) (Fin N) ℝ := fun s => Real.exp (-(θ s)) • U s
  have hMs_c : ∀ i j : Fin N, ContinuousOn
      (fun s => connHiggsMatrix n (strictUpperConn A) (strictUpperHiggs Φ) c.γ c.γ' s i j)
      (Icc 0 1) := by
    intro i j
    by_cases hij : i < j
    · exact (hM_c i j).congr fun s _ => by
        simp [connHiggsMatrix, strictUpperConn, strictUpperHiggs, hij]
    · exact (continuousOn_const (c := (0 : ℝ))).congr fun s _ => by
        simp [connHiggsMatrix, strictUpperConn, strictUpperHiggs, hij]
  have hMs_u : ∀ s ∈ Icc (0 : ℝ) 1,
      IsStrictlyUpperTriangular
        (connHiggsMatrix n (strictUpperConn A) (strictUpperHiggs Φ) c.γ c.γ' s) := by
    intro s _ i j hij
    have hnot : ¬(i < j) := not_lt.2 (Fin.le_def.2 hij)
    simp [connHiggsMatrix, strictUpperConn, strictUpperHiggs, hnot]
  have hU_sol : IsParallelTransportSol n (strictUpperConn A) (strictUpperHiggs Φ) c U :=
    (unipotentParallelTransport_isSol hMs_c hMs_u).1
  have hθ_cont : ContinuousOn θ (Icc 0 1) := by
    have hint : IntervalIntegrable fθ volume 0 1 :=
      hθ_c.intervalIntegrable_of_Icc (μ := volume) zero_le_one
    have hprim := intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
    rwa [uIcc_of_le zero_le_one] at hprim
  have hY_sol : IsParallelTransportSol n A Φ c Y := by
    refine ⟨fun i j => ((Real.continuous_exp.comp_continuousOn hθ_cont.neg).mul
        (hU_sol.1 i j)).congr fun _ _ => rfl, ?_, ?_⟩
    · intro i j r hr
      have hint : IntervalIntegrable fθ volume 0 r :=
        (hθ_c.mono (Icc_subset_Icc_right hr.2.le)).intervalIntegrable_of_Icc (μ := volume) hr.1.le
      have hsm : StronglyMeasurableAtFilter fθ (𝓝 r) volume :=
        (hθ_c.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r hr
      have hca : ContinuousAt fθ r := hθ_c.continuousAt (Icc_mem_nhds hr.1 hr.2)
      have hd_exp : HasDerivAt (fun s => Real.exp (-(θ s))) (-(fθ r) * Real.exp (-(θ r))) r := by
        have h1 := ((intervalIntegral.integral_hasDerivAt_right hint hsm hca).neg).exp
        exact h1.congr_deriv (by simp only [Pi.neg_apply]; dsimp only [θ]; ring)
      have hmul := hd_exp.mul (hU_sol.2.1 i j r hr)
      refine hmul.congr_deriv ?_
      have hMsplit : connHiggsMatrix n A Φ c.γ c.γ' r =
          fθ r • (1 : Matrix (Fin N) (Fin N) ℝ) +
            connHiggsMatrix n (strictUpperConn A) (strictUpperHiggs Φ) c.γ c.γ' r := by
        ext p q
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, connHiggsMatrix,
          Matrix.of_apply, strictUpperConn, strictUpperHiggs]
        rcases lt_trichotomy p q with hlt | rfl | hgt
        · rw [Matrix.one_apply_ne (ne_of_lt hlt), mul_zero, zero_add, ite_eq_left hlt,
            ite_eq_left hlt]
        · rw [Matrix.one_apply_eq, mul_one, ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _)]
          obtain ⟨hA_eq, hΦ_eq⟩ := hdiag r (Ioo_subset_Icc_self hr) p
          simp [fθ, hA_eq, hΦ_eq]
        · rw [Matrix.one_apply_ne (ne_of_gt hgt), mul_zero, zero_add,
            ite_eq_right (not_lt.2 hgt.le), ite_eq_right (not_lt.2 hgt.le)]
          have h0 := hM_u r (Ioo_subset_Icc_self hr) hgt
          simp only [connHiggsMatrix, Matrix.of_apply] at h0
          simp [h0]
      have hmat : (-(fθ r) * Real.exp (-(θ r))) • U r +
          Real.exp (-(θ r)) •
            (-(connHiggsMatrix n (strictUpperConn A) (strictUpperHiggs Φ) c.γ c.γ' r * U r)) =
          -(connHiggsMatrix n A Φ c.γ c.γ' r * Y r) := by
        dsimp only [Y]
        rw [hMsplit, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.one_mul]
        ext a b
        simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      exact congr_fun (congr_fun hmat i) j
    · simp [Y, θ, hU_sol.2.2]
  exact (borelParallelTransport_unique hM_c hM_u hY_sol ht).symm

/-! ## Section 3: General Borel `B_N^+(ℝ)` Diagonal & Determinant-Trace Rigidity -/

omit [CompleteSpace V] in
private lemma connHiggsMatrix_cont_of_ball {N : ℕ} {n : ℝ → ℝ} {R : ℝ} {x y : V}
    {A : Fin N → Fin N → V → V} {DA : Fin N → Fin N → V → V →L[ℝ] V}
    {Φ : Fin N → Fin N → V → ℝ}
    (hn_c : ContinuousOn n (Icc 0 R))
    (hA : ∀ i j : Fin N, IsC1VectorFieldOnBall (A i j) (DA i j) R)
    (hΦ : ∀ i j : Fin N, ContinuousOn (Φ i j) (Metric.closedBall 0 R))
    (c : AdmissibleRadialCurve R x y) :
    ∀ i j : Fin N, ContinuousOn (fun t => connHiggsMatrix n A Φ c.γ c.γ' t i j) (Icc 0 1) := by
  have hγ_c : ContinuousOn c.γ (Icc 0 1) := fun t ht => (c.hasDeriv t ht).continuousWithinAt
  have hγ_maps : MapsTo c.γ (Icc 0 1) (Metric.closedBall 0 R) := fun t ht =>
    Metric.mem_closedBall.2 (by rw [dist_zero_right]; exact c.in_ball t ht)
  have hnγ_c : ContinuousOn (fun t => n ‖c.γ t‖) (Icc 0 1) :=
    hn_c.comp hγ_c.norm fun t ht => ⟨norm_nonneg _, c.in_ball t ht⟩
  intro i j
  exact (((hA i j).cont_A.comp hγ_c hγ_maps).inner c.cont_deriv).add
    ((((hΦ i j).comp hγ_c hγ_maps).mul hnγ_c).mul c.cont_deriv.norm)

omit [CompleteSpace V] in
private lemma connHiggsMatrix_cont_of_outerShell {N : ℕ} {n : ℝ → ℝ} {R r₀ : ℝ} {x y : V}
    {A : Fin N → Fin N → V → V} {DA : Fin N → Fin N → V → V →L[ℝ] V}
    {Φ : Fin N → Fin N → V → ℝ}
    (hn_c : ContinuousOn n (Icc 0 R))
    (hA : ∀ i j : Fin N, IsC1VectorFieldOnBall (A i j) (DA i j) R)
    (hΦ : ∀ i j : Fin N, ContinuousOn (Φ i j) (Metric.closedBall 0 R \ Metric.ball 0 r₀))
    (c : AdmissibleRadialCurve R x y) (hAvoid : ∀ t ∈ Icc (0 : ℝ) 1, r₀ < ‖c.γ t‖) :
    ∀ i j : Fin N, ContinuousOn (fun t => connHiggsMatrix n A Φ c.γ c.γ' t i j) (Icc 0 1) := by
  have hγ_c : ContinuousOn c.γ (Icc 0 1) := fun t ht => (c.hasDeriv t ht).continuousWithinAt
  have hγ_maps : MapsTo c.γ (Icc 0 1) (Metric.closedBall 0 R) := fun t ht =>
    Metric.mem_closedBall.2 (by rw [dist_zero_right]; exact c.in_ball t ht)
  have hγ_shell : MapsTo c.γ (Icc 0 1) (Metric.closedBall 0 R \ Metric.ball 0 r₀) := fun t ht =>
    ⟨hγ_maps ht, by rw [Metric.mem_ball, dist_zero_right, not_lt]; exact (hAvoid t ht).le⟩
  have hnγ_c : ContinuousOn (fun t => n ‖c.γ t‖) (Icc 0 1) :=
    hn_c.comp hγ_c.norm fun t ht => ⟨norm_nonneg _, c.in_ball t ht⟩
  intro i j
  exact (((hA i j).cont_A.comp hγ_c hγ_maps).inner c.cont_deriv).add
    ((((hΦ i j).comp hγ_c hγ_shell).mul hnγ_c).mul c.cont_deriv.norm)

omit [CompleteSpace V] in
private lemma borelDiagPhase_eq_dopplerXRay {N : ℕ} {n : ℝ → ℝ} {R : ℝ} {x y : V}
    {A : Fin N → Fin N → V → V} {Φ : Fin N → Fin N → V → ℝ}
    {c : AdmissibleRadialCurve R x y} (i : Fin N)
    (hiA : IntervalIntegrable (fun t => inner ℝ (A i i (c.γ t)) (c.γ' t)) volume 0 1)
    (hiΦ : IntervalIntegrable (fun t => Φ i i (c.γ t) * n ‖c.γ t‖ * ‖c.γ' t‖) volume 0 1) :
    borelDiagPhase n A Φ c i 1 = dopplerXRay n (Φ i i) (A i i) c.γ c.γ' := by
  dsimp only [borelDiagPhase, connHiggsMatrix, Matrix.of_apply, dopplerXRay,
    geodesicXRayIntegral, oneFormXRayIntegral]
  rw [intervalIntegral.integral_add hiA hiΦ, add_comm]

/-- **General Borel `B_N^+(ℝ)` Global Diagonal Rigidity (3D, ZERO Equal-Diagonal Assumption!):**
For ANY matrix dimension `N : ℕ`, ANY `C²` simple Herglotz radial index `n` on `[0, R]`, and ANY
two completely arbitrary upper-triangular `C¹` matrix connections `A₁, A₂` and continuous Higgs
fields `Φ₁, Φ₂`, if their nonlinear Borel scattering matrices coincide along all minimizing curves,
then for EVERY diagonal slot `i : Fin N`:
1. `Φ₁ i i = Φ₂ i i` everywhere on `Metric.closedBall 0 R`,
2. `A₂ i i - A₁ i i = ∇u_i` on `Metric.ball 0 R` for a continuous potential `u_i` with
   `u_i|_{S²_R} = 0`, and
3. `curl (A₂ i i - A₁ i i) = 0` everywhere on `Metric.closedBall 0 R`. -/
theorem curved_herglotz_borel_diagonal_rigidity_3D {N : ℕ} {n : ℝ → ℝ} {R : ℝ}
    {A₁ A₂ : Fin N → Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {DA₁ DA₂ : Fin N → Fin N → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    {Φ₁ Φ₂ : Fin N → Fin N → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hR : 0 < R) (hH : IsC2SimpleHerglotzRadial n R)
    (hA₁ : ∀ i j : Fin N, IsC1VectorFieldOnBall (A₁ i j) (DA₁ i j) R)
    (hA₂ : ∀ i j : Fin N, IsC1VectorFieldOnBall (A₂ i j) (DA₂ i j) R)
    (hΦ₁ : ∀ i j : Fin N, ContinuousOn (Φ₁ i j) (Metric.closedBall 0 R))
    (hΦ₂ : ∀ i j : Fin N, ContinuousOn (Φ₂ i j) (Metric.closedBall 0 R))
    (hscat : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen n c.γ c.γ' = radialBdryDist n R x y →
        borelParallelTransport n A₁ Φ₁ c 1 = borelParallelTransport n A₂ Φ₂ c 1) :
    ∀ i : Fin N,
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, Φ₂ i i x = Φ₁ i i x) ∧
      ((∃ u : EuclideanSpace ℝ (Fin 3) → ℝ,
        ContinuousOn u (Metric.closedBall 0 R) ∧
        (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, u x = 0) ∧
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R,
          HasFDerivAt u (innerSL ℝ (A₂ i i x - A₁ i i x)) x)) ∧
        (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
          ∀ w₁ w₂ : EuclideanSpace ℝ (Fin 3),
            inner ℝ ((DA₂ i i x - DA₁ i i x) w₁) w₂ =
              inner ℝ ((DA₂ i i x - DA₁ i i x) w₂) w₁)) := by
  intro i
  refine curved_herglotz_joint_doppler_difference_rigidity_3D hR hH (hΦ₂ i i) (hΦ₁ i i)
    (hA₂ i i) (hA₁ i i) ?_
  intro x hx y hy c hmin
  have h1 := congr_fun (congr_fun (hscat x hx y hy c hmin) i) i
  rw [borelParallelTransport_diag n A₁ Φ₁ c ⟨zero_le_one, le_rfl⟩ i,
      borelParallelTransport_diag n A₂ Φ₂ c ⟨zero_le_one, le_rfl⟩ i] at h1
  have hθ : borelDiagPhase n A₁ Φ₁ c i 1 = borelDiagPhase n A₂ Φ₂ c i 1 :=
    neg_inj.1 (Real.exp_injective h1)
  have hγ_c : ContinuousOn c.γ (Icc 0 1) := fun t ht => (c.hasDeriv t ht).continuousWithinAt
  have hγ_maps : MapsTo c.γ (Icc 0 1) (Metric.closedBall 0 R) := fun t ht =>
    Metric.mem_closedBall.2 (by rw [dist_zero_right]; exact c.in_ball t ht)
  have hnγ_c : ContinuousOn (fun t => n ‖c.γ t‖) (Icc 0 1) :=
    hH.simple.cont.comp hγ_c.norm fun t ht => ⟨norm_nonneg _, c.in_ball t ht⟩
  have hiA₁ : IntervalIntegrable (fun t => inner ℝ (A₁ i i (c.γ t)) (c.γ' t)) volume 0 1 :=
    (((hA₁ i i).cont_A.comp hγ_c hγ_maps).inner c.cont_deriv).intervalIntegrable_of_Icc
      (μ := volume) zero_le_one
  have hiA₂ : IntervalIntegrable (fun t => inner ℝ (A₂ i i (c.γ t)) (c.γ' t)) volume 0 1 :=
    (((hA₂ i i).cont_A.comp hγ_c hγ_maps).inner c.cont_deriv).intervalIntegrable_of_Icc
      (μ := volume) zero_le_one
  have hiΦ₁ : IntervalIntegrable (fun t => Φ₁ i i (c.γ t) * n ‖c.γ t‖ * ‖c.γ' t‖) volume 0 1 :=
    ((((hΦ₁ i i).comp hγ_c hγ_maps).mul hnγ_c).mul c.cont_deriv.norm).intervalIntegrable_of_Icc
      (μ := volume) zero_le_one
  have hiΦ₂ : IntervalIntegrable (fun t => Φ₂ i i (c.γ t) * n ‖c.γ t‖ * ‖c.γ' t‖) volume 0 1 :=
    ((((hΦ₂ i i).comp hγ_c hγ_maps).mul hnγ_c).mul c.cont_deriv.norm).intervalIntegrable_of_Icc
      (μ := volume) zero_le_one
  rw [borelDiagPhase_eq_dopplerXRay i hiA₁ hiΦ₁, borelDiagPhase_eq_dopplerXRay i hiA₂ hiΦ₂] at hθ
  exact hθ.symm

/-- **Determinant-Only Non-Abelian Abel–Liouville Trace Rigidity (3D):**
Even if ONLY the scalar determinant `Matrix.det (W(1))` of the nonlinear Borel scattering matrix
is measured along minimizing geodesics, it uniquely determines the **trace Higgs field**
`∑ i, Φ_{ii}` and determines the **trace connection** `∑ i, A_{ii}` up to a boundary-vanishing
gradient `∇u_tr` (with `curl(tr A₂ - tr A₁) = 0`)! -/
theorem curved_herglotz_borel_det_trace_rigidity_3D {N : ℕ} {n : ℝ → ℝ} {R : ℝ}
    {A₁ A₂ : Fin N → Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {DA₁ DA₂ : Fin N → Fin N → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    {Φ₁ Φ₂ : Fin N → Fin N → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hR : 0 < R) (hH : IsC2SimpleHerglotzRadial n R)
    (hA₁ : ∀ i j : Fin N, IsC1VectorFieldOnBall (A₁ i j) (DA₁ i j) R)
    (hA₂ : ∀ i j : Fin N, IsC1VectorFieldOnBall (A₂ i j) (DA₂ i j) R)
    (hΦ₁ : ∀ i j : Fin N, ContinuousOn (Φ₁ i j) (Metric.closedBall 0 R))
    (hΦ₂ : ∀ i j : Fin N, ContinuousOn (Φ₂ i j) (Metric.closedBall 0 R))
    (hdet : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen n c.γ c.γ' = radialBdryDist n R x y →
        (borelParallelTransport n A₁ Φ₁ c 1).det = (borelParallelTransport n A₂ Φ₂ c 1).det) :
    (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∑ i : Fin N, Φ₂ i i x = ∑ i : Fin N, Φ₁ i i x) ∧
    ((∃ u : EuclideanSpace ℝ (Fin 3) → ℝ,
      ContinuousOn u (Metric.closedBall 0 R) ∧
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, u x = 0) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R,
        HasFDerivAt u (innerSL ℝ ((∑ i : Fin N, A₂ i i x) - ∑ i : Fin N, A₁ i i x)) x)) ∧
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
        ∀ w₁ w₂ : EuclideanSpace ℝ (Fin 3),
          inner ℝ (((∑ i : Fin N, DA₂ i i x) - ∑ i : Fin N, DA₁ i i x) w₁) w₂ =
            inner ℝ (((∑ i : Fin N, DA₂ i i x) - ∑ i : Fin N, DA₁ i i x) w₂) w₁)) := by
  let trA₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x => ∑ i : Fin N, A₁ i i x
  let trA₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x => ∑ i : Fin N, A₂ i i x
  let DtrA₁ : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := fun x => ∑ i : Fin N, DA₁ i i x
  let DtrA₂ : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := fun x => ∑ i : Fin N, DA₂ i i x
  let trΦ₁ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => ∑ i : Fin N, Φ₁ i i x
  let trΦ₂ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => ∑ i : Fin N, Φ₂ i i x
  have htrA₁ : IsC1VectorFieldOnBall trA₁ DtrA₁ R :=
    ⟨fun x hx => HasFDerivWithinAt.fun_sum fun i _ => (hA₁ i i).hasFDeriv x hx,
     continuousOn_finsetSum Finset.univ fun i _ => (hA₁ i i).cont_A,
     continuousOn_finsetSum Finset.univ fun i _ => (hA₁ i i).cont_DA⟩
  have htrA₂ : IsC1VectorFieldOnBall trA₂ DtrA₂ R :=
    ⟨fun x hx => HasFDerivWithinAt.fun_sum fun i _ => (hA₂ i i).hasFDeriv x hx,
     continuousOn_finsetSum Finset.univ fun i _ => (hA₂ i i).cont_A,
     continuousOn_finsetSum Finset.univ fun i _ => (hA₂ i i).cont_DA⟩
  have htrΦ₁ : ContinuousOn trΦ₁ (Metric.closedBall 0 R) :=
    continuousOn_finsetSum Finset.univ fun i _ => hΦ₁ i i
  have htrΦ₂ : ContinuousOn trΦ₂ (Metric.closedBall 0 R) :=
    continuousOn_finsetSum Finset.univ fun i _ => hΦ₂ i i
  refine curved_herglotz_joint_doppler_difference_rigidity_3D hR hH htrΦ₂ htrΦ₁ htrA₂ htrA₁ ?_
  intro x hx y hy c hmin
  have hM₁_c := connHiggsMatrix_cont_of_ball hH.simple.cont hA₁ hΦ₁ c
  have hM₂_c := connHiggsMatrix_cont_of_ball hH.simple.cont hA₂ hΦ₂ c
  have hd := hdet x hx y hy c hmin
  rw [borelParallelTransport_det hM₁_c ⟨zero_le_one, le_rfl⟩,
      borelParallelTransport_det hM₂_c ⟨zero_le_one, le_rfl⟩] at hd
  have htr_int : (∫ s in (0 : ℝ)..1, Matrix.trace (connHiggsMatrix n A₁ Φ₁ c.γ c.γ' s)) =
      ∫ s in (0 : ℝ)..1, Matrix.trace (connHiggsMatrix n A₂ Φ₂ c.γ c.γ' s) :=
    neg_inj.1 (Real.exp_injective hd)
  have hγ_c : ContinuousOn c.γ (Icc 0 1) := fun t ht => (c.hasDeriv t ht).continuousWithinAt
  have hγ_maps : MapsTo c.γ (Icc 0 1) (Metric.closedBall 0 R) := fun t ht =>
    Metric.mem_closedBall.2 (by rw [dist_zero_right]; exact c.in_ball t ht)
  have hnγ_c : ContinuousOn (fun t => n ‖c.γ t‖) (Icc 0 1) :=
    hH.simple.cont.comp hγ_c.norm fun t ht => ⟨norm_nonneg _, c.in_ball t ht⟩
  have htr_eq : ∀ (A : Fin N → Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (DA : Fin N → Fin N → EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
      (Φ : Fin N → Fin N → EuclideanSpace ℝ (Fin 3) → ℝ),
      (∀ i j, IsC1VectorFieldOnBall (A i j) (DA i j) R) →
      (∀ i j, ContinuousOn (Φ i j) (Metric.closedBall 0 R)) →
      (∫ s in (0 : ℝ)..1, Matrix.trace (connHiggsMatrix n A Φ c.γ c.γ' s)) =
        dopplerXRay n (fun z => ∑ i : Fin N, Φ i i z)
          (fun z => ∑ i : Fin N, A i i z) c.γ c.γ' := by
    intro A DA Φ hA hΦ
    have hpt : ∀ s : ℝ, Matrix.trace (connHiggsMatrix n A Φ c.γ c.γ' s) =
        (∑ i : Fin N, Φ i i (c.γ s)) * n ‖c.γ s‖ * ‖c.γ' s‖ +
          inner ℝ (∑ i : Fin N, A i i (c.γ s)) (c.γ' s) := fun s => by
      simp only [Matrix.trace, Matrix.diag, connHiggsMatrix, Matrix.of_apply,
        Finset.sum_add_distrib, Finset.sum_mul, sum_inner, add_comm]
    simp_rw [hpt]
    have hi1 : IntervalIntegrable
        (fun s => (∑ i : Fin N, Φ i i (c.γ s)) * n ‖c.γ s‖ * ‖c.γ' s‖) volume 0 1 :=
      (((continuousOn_finsetSum Finset.univ fun i _ => (hΦ i i).comp hγ_c hγ_maps).mul hnγ_c).mul
        c.cont_deriv.norm).intervalIntegrable_of_Icc (μ := volume) zero_le_one
    have hi2 : IntervalIntegrable
        (fun s => inner ℝ (∑ i : Fin N, A i i (c.γ s)) (c.γ' s)) volume 0 1 :=
      ((continuousOn_finsetSum Finset.univ fun i _ =>
        (hA i i).cont_A.comp hγ_c hγ_maps).inner c.cont_deriv).intervalIntegrable_of_Icc
        (μ := volume) zero_le_one
    rw [intervalIntegral.integral_add hi1 hi2]
    rfl
  rw [htr_eq A₁ DA₁ Φ₁ hA₁ hΦ₁, htr_eq A₂ DA₂ Φ₂ hA₂ hΦ₂] at htr_int
  exact htr_int.symm

/-- **Outer-Shell General Borel `B_N^+(ℝ)` Diagonal Rigidity (3D):**
For ANY `0 < r₀ < R`, matching nonlinear Borel scattering matrices along minimizing geodesics
avoiding `Metric.closedBall 0 r₀` recovers EVERY diagonal Higgs field `Φ₁ i i = Φ₂ i i` and EVERY
diagonal connection `A₂ i i - A₁ i i = ∇u_i` (`u_i|_{S²_R} = 0`) on
`Metric.closedBall 0 R \ Metric.ball 0 r₀` (unrestricted inside `Metric.ball 0 r₀`!). -/
theorem curved_herglotz_outerShell_borel_diagonal_rigidity_3D {N : ℕ} {n : ℝ → ℝ} {R r₀ : ℝ}
    {A₁ A₂ : Fin N → Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {DA₁ DA₂ : Fin N → Fin N → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    {Φ₁ Φ₂ : Fin N → Fin N → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hR : 0 < R) (hr₀0 : 0 < r₀) (hr₀R : r₀ < R) (hH : IsC2SimpleHerglotzRadial n R)
    (hA₁ : ∀ i j : Fin N, IsC1VectorFieldOnBall (A₁ i j) (DA₁ i j) R)
    (hA₂ : ∀ i j : Fin N, IsC1VectorFieldOnBall (A₂ i j) (DA₂ i j) R)
    (hΦ₁ : ∀ i j : Fin N, ContinuousOn (Φ₁ i j) (Metric.closedBall 0 R \ Metric.ball 0 r₀))
    (hΦ₂ : ∀ i j : Fin N, ContinuousOn (Φ₂ i j) (Metric.closedBall 0 R \ Metric.ball 0 r₀))
    (hscat : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen n c.γ c.γ' = radialBdryDist n R x y →
        (∀ t ∈ Icc (0 : ℝ) 1, r₀ < ‖c.γ t‖) →
        borelParallelTransport n A₁ Φ₁ c 1 = borelParallelTransport n A₂ Φ₂ c 1) :
    ∀ i : Fin N,
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.ball 0 r₀,
        Φ₂ i i x = Φ₁ i i x) ∧
      ((∃ u : EuclideanSpace ℝ (Fin 3) → ℝ,
        ContinuousOn u (Metric.closedBall 0 R \ Metric.ball 0 r₀) ∧
        (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, u x = 0) ∧
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.closedBall 0 r₀,
          HasFDerivAt u (innerSL ℝ (A₂ i i x - A₁ i i x)) x)) ∧
        (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.ball 0 r₀,
          ∀ w₁ w₂ : EuclideanSpace ℝ (Fin 3),
            inner ℝ ((DA₂ i i x - DA₁ i i x) w₁) w₂ =
              inner ℝ ((DA₂ i i x - DA₁ i i x) w₂) w₁)) := by
  intro i
  have hAdiff : IsC1VectorFieldOnBall (fun x => A₂ i i x - A₁ i i x)
      (fun x => DA₂ i i x - DA₁ i i x) R :=
    ⟨fun x hx => ((hA₂ i i).hasFDeriv x hx).sub ((hA₁ i i).hasFDeriv x hx),
     (hA₂ i i).cont_A.sub (hA₁ i i).cont_A,
     (hA₂ i i).cont_DA.sub (hA₁ i i).cont_DA⟩
  have hres := curved_herglotz_outerShell_joint_doppler_xray_rigidity_3D hR hr₀0 hr₀R hH
    ((hΦ₂ i i).sub (hΦ₁ i i)) hAdiff ?_
  · exact ⟨fun x hx => sub_eq_zero.1 (hres.1 x hx), hres.2⟩
  · intro x hx y hy c hmin hAvoid
    have h1 := congr_fun (congr_fun (hscat x hx y hy c hmin hAvoid) i) i
    rw [borelParallelTransport_diag n A₁ Φ₁ c ⟨zero_le_one, le_rfl⟩ i,
        borelParallelTransport_diag n A₂ Φ₂ c ⟨zero_le_one, le_rfl⟩ i] at h1
    have hθ : borelDiagPhase n A₁ Φ₁ c i 1 = borelDiagPhase n A₂ Φ₂ c i 1 :=
      neg_inj.1 (Real.exp_injective h1)
    have hγ_c : ContinuousOn c.γ (Icc 0 1) := fun t ht => (c.hasDeriv t ht).continuousWithinAt
    have hγ_maps : MapsTo c.γ (Icc 0 1) (Metric.closedBall 0 R) := fun t ht =>
      Metric.mem_closedBall.2 (by rw [dist_zero_right]; exact c.in_ball t ht)
    have hγ_shell : MapsTo c.γ (Icc 0 1) (Metric.closedBall 0 R \ Metric.ball 0 r₀) := fun t ht =>
      ⟨hγ_maps ht, by rw [Metric.mem_ball, dist_zero_right, not_lt]; exact (hAvoid t ht).le⟩
    have hnγ_c : ContinuousOn (fun t => n ‖c.γ t‖) (Icc 0 1) :=
      hH.simple.cont.comp hγ_c.norm fun t ht => ⟨norm_nonneg _, c.in_ball t ht⟩
    have hiA₁ : IntervalIntegrable (fun t => inner ℝ (A₁ i i (c.γ t)) (c.γ' t)) volume 0 1 :=
      (((hA₁ i i).cont_A.comp hγ_c hγ_maps).inner c.cont_deriv).intervalIntegrable_of_Icc
        (μ := volume) zero_le_one
    have hiA₂ : IntervalIntegrable (fun t => inner ℝ (A₂ i i (c.γ t)) (c.γ' t)) volume 0 1 :=
      (((hA₂ i i).cont_A.comp hγ_c hγ_maps).inner c.cont_deriv).intervalIntegrable_of_Icc
        (μ := volume) zero_le_one
    have hiΦ₁ : IntervalIntegrable (fun t => Φ₁ i i (c.γ t) * n ‖c.γ t‖ * ‖c.γ' t‖) volume 0 1 :=
      ((((hΦ₁ i i).comp hγ_c hγ_shell).mul hnγ_c).mul c.cont_deriv.norm).intervalIntegrable_of_Icc
        (μ := volume) zero_le_one
    have hiΦ₂ : IntervalIntegrable (fun t => Φ₂ i i (c.γ t) * n ‖c.γ t‖ * ‖c.γ' t‖) volume 0 1 :=
      ((((hΦ₂ i i).comp hγ_c hγ_shell).mul hnγ_c).mul c.cont_deriv.norm).intervalIntegrable_of_Icc
        (μ := volume) zero_le_one
    rw [borelDiagPhase_eq_dopplerXRay i hiA₁ hiΦ₁, borelDiagPhase_eq_dopplerXRay i hiA₂ hiΦ₂] at hθ
    dsimp only [dopplerXRay, geodesicXRayIntegral, oneFormXRayIntegral] at hθ ⊢
    simp only [Pi.sub_apply]
    have hfsub : (∫ t in (0 : ℝ)..1, (Φ₂ i i (c.γ t) - Φ₁ i i (c.γ t)) * n ‖c.γ t‖ * ‖c.γ' t‖) =
        (∫ t in (0 : ℝ)..1, Φ₂ i i (c.γ t) * n ‖c.γ t‖ * ‖c.γ' t‖) -
          ∫ t in (0 : ℝ)..1, Φ₁ i i (c.γ t) * n ‖c.γ t‖ * ‖c.γ' t‖ := by
      rw [← intervalIntegral.integral_sub hiΦ₂ hiΦ₁]
      refine intervalIntegral.integral_congr fun t _ => by ring
    have hAsub : (∫ t in (0 : ℝ)..1, inner ℝ (A₂ i i (c.γ t) - A₁ i i (c.γ t)) (c.γ' t)) =
        (∫ t in (0 : ℝ)..1, inner ℝ (A₂ i i (c.γ t)) (c.γ' t)) -
          ∫ t in (0 : ℝ)..1, inner ℝ (A₁ i i (c.γ t)) (c.γ' t) := by
      rw [← intervalIntegral.integral_sub hiA₂ hiA₁]
      refine intervalIntegral.integral_congr fun t _ => inner_sub_left _ _ _
    rw [hfsub, hAsub]
    linarith

/-! ## Section 4: `C¹` Positive Borel Gauge Calculus & Global Nonlinear `B_N^+(ℝ)` Rigidity -/

omit [CompleteSpace V] in
/-- A `C¹` positive Borel gauge transformation `G : V → B_N^+(ℝ)` on `Metric.closedBall 0 R` with
`G|_{S²_R} = 1`, `C¹` upper-triangular gradient `gradG`, and non-constant determinant
`det(G(x)) = ∏ i, G(x)_{ii} > 0`. -/
structure IsC1BorelGaugeOnBall {N : ℕ} (G : V → Matrix (Fin N) (Fin N) ℝ)
    (gradG : Fin N → Fin N → V → V) (DgradG : Fin N → Fin N → V → V →L[ℝ] V) (R : ℝ) : Prop where
  borelPos : ∀ x ∈ Metric.closedBall (0 : V) R, IsBorelPosMatrix (G x)
  bdry : ∀ x ∈ Metric.sphere (0 : V) R, G x = 1
  cont_G : ∀ i j : Fin N, ContinuousOn (fun x => G x i j) (Metric.closedBall 0 R)
  hasFDeriv_G : ∀ i j : Fin N, ∀ x ∈ Metric.closedBall (0 : V) R,
    HasFDerivWithinAt (fun z => G z i j) (innerSL ℝ (gradG i j x)) (Metric.closedBall 0 R) x
  c1_gradG : ∀ i j : Fin N, IsC1VectorFieldOnBall (gradG i j) (DgradG i j) R
  upper_gradG : ∀ x ∈ Metric.closedBall (0 : V) R,
    ∀ i j : Fin N, j.val < i.val → gradG i j x = 0

omit [CompleteSpace V] in
private lemma isC1VectorField_smul_b {R : ℝ} {f : V → ℝ} {gradf : V → V} {A : V → V}
    {DA : V → V →L[ℝ] V}
    (hf_c : ContinuousOn f (Metric.closedBall 0 R))
    (hgradf_c : ContinuousOn gradf (Metric.closedBall 0 R))
    (hf_d : ∀ x ∈ Metric.closedBall (0 : V) R,
      HasFDerivWithinAt f (innerSL ℝ (gradf x)) (Metric.closedBall 0 R) x)
    (hA : IsC1VectorFieldOnBall A DA R) :
    ∃ D : V → V →L[ℝ] V, IsC1VectorFieldOnBall (fun x => f x • A x) D R := by
  refine ⟨fun x => f x • DA x + (innerSL ℝ (gradf x)).smulRight (A x), ?_, ?_, ?_⟩
  · intro x hx; exact (hf_d x hx).fun_smul (hA.hasFDeriv x hx)
  · exact hf_c.smul hA.cont_A
  · refine (hf_c.smul hA.cont_DA).add ?_
    exact ((ContinuousLinearMap.smulRightL ℝ V V).continuous.comp_continuousOn
      ((innerSL ℝ (E := V)).continuous.comp_continuousOn hgradf_c)).clm_apply hA.cont_A

omit [CompleteSpace V] in
private lemma isC1VectorField_sum_b {ι : Type*} {R : ℝ} (s : Finset ι) {f : ι → V → V}
    (hf : ∀ k ∈ s, ∃ Df : V → V →L[ℝ] V, IsC1VectorFieldOnBall (f k) Df R) :
    ∃ D : V → V →L[ℝ] V, IsC1VectorFieldOnBall (fun x => ∑ k ∈ s, f k x) D R := by
  classical
  choose Df hDf using fun k (hk : k ∈ s) => hf k hk
  let Df' : ι → V → V →L[ℝ] V := fun k => if hk : k ∈ s then Df k hk else 0
  refine ⟨fun x => ∑ k ∈ s, Df' k x, ?_, ?_, ?_⟩
  · intro x hx
    exact HasFDerivWithinAt.fun_sum (u := s) (A := fun k z => f k z)
      (A' := fun k => Df' k x) fun k hk => by
        simp only [Df', hk, ↓reduceDIte]; exact (hDf k hk).hasFDeriv x hx
  · exact continuousOn_finsetSum s fun k hk => (hDf k hk).cont_A
  · exact continuousOn_finsetSum s fun k hk => by
      simp only [Df', hk, ↓reduceDIte]; exact (hDf k hk).cont_DA

omit [CompleteSpace V] in
private lemma hasFDerivWithinAt_closedBall_of_ball_b {R : ℝ} {v : V → ℝ} {A : V → V}
    (hv_c : ContinuousOn v (Metric.closedBall 0 R))
    (hA_c : ContinuousOn A (Metric.closedBall 0 R))
    (hv_d : ∀ x ∈ Metric.ball (0 : V) R, HasFDerivAt v (innerSL ℝ (A x)) x) :
    ∀ x ∈ Metric.closedBall (0 : V) R,
      HasFDerivWithinAt v (innerSL ℝ (A x)) (Metric.closedBall 0 R) x := by
  intro x hx
  have hseg_in : ∀ y ∈ Metric.closedBall (0 : V) R, ∀ t ∈ Icc (0 : ℝ) 1,
      x + t • (y - x) ∈ Metric.closedBall (0 : V) R := fun y hy t ht => by
    have hcomb : x + t • (y - x) = (1 - t) • x + t • y := by module
    rw [hcomb]
    exact (convex_closedBall (0 : V) R) hx hy (sub_nonneg.2 ht.2) ht.1 (by ring)
  have hseg_open : ∀ y ∈ Metric.closedBall (0 : V) R, y ≠ x → ∀ t ∈ Ioo (0 : ℝ) 1,
      x + t • (y - x) ∈ Metric.ball (0 : V) R := by
    intro y hy hyx t ht
    rw [Metric.mem_ball, dist_zero_right]
    have hxle : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hyle : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
    have hRnn : 0 ≤ R := (norm_nonneg x).trans hxle
    have hcomb : x + t • (y - x) = (1 - t) • x + t • y := by module
    have hsq_id : ‖(1 - t) • x + t • y‖ ^ 2 =
        (1 - t) * ‖x‖ ^ 2 + t * ‖y‖ ^ 2 - t * (1 - t) * ‖y - x‖ ^ 2 := by
      rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, inner_smul_left,
        inner_smul_right, Real.norm_of_nonneg (sub_nonneg.2 ht.2.le),
        Real.norm_of_nonneg ht.1.le, real_inner_comm y x]
      simp only [conj_trivial]; ring
    have hpos : 0 < t * (1 - t) * ‖y - x‖ ^ 2 :=
      mul_pos (mul_pos ht.1 (sub_pos.2 ht.2)) (sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hyx)))
    have hsq_lt : ‖x + t • (y - x)‖ ^ 2 < R ^ 2 := by
      rw [hcomb, hsq_id]
      have hx2 : ‖x‖ ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith [norm_nonneg x]) hxle
      have hy2 : ‖y‖ ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith [norm_nonneg y]) hyle
      nlinarith [ht.1, sub_nonneg.2 ht.2.le]
    nlinarith [norm_nonneg (x + t • (y - x))]
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hA_close⟩ := Metric.continuousWithinAt_iff.1 (hA_c x hx) ε hε
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ, hδ, fun y hdy hy => ?_⟩
  by_cases hyx : y = x
  · subst hyx; simp
  · let g : ℝ → ℝ := fun t => v (x + t • (y - x))
    have hline_c : ContinuousOn (fun t : ℝ => x + t • (y - x)) (Icc 0 1) :=
      continuousOn_const.add (continuousOn_id.smul continuousOn_const)
    have hg_c : ContinuousOn g (Icc 0 1) := hv_c.comp hline_c (hseg_in y hy)
    have hg_d : ∀ t ∈ Ioo (0 : ℝ) 1,
        HasDerivAt g (inner ℝ (A (x + t • (y - x))) (y - x)) t := fun t ht => by
      have h1 : HasDerivAt (fun s : ℝ => x + s • (y - x)) (y - x) t := by
        simpa using ((hasDerivAt_id' t).smul_const (y - x)).const_add x
      have h2 := (hv_d (x + t • (y - x)) (hseg_open y hy hyx t ht)).comp_hasDerivAt t h1
      simpa [g, Function.comp_def, innerSL_apply_apply] using h2
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g
      (fun t => inner ℝ (A (x + t • (y - x))) (y - x)) zero_lt_one hg_c hg_d
    have hvy : v y - v x = inner ℝ (A (x + ξ • (y - x))) (y - x) := by
      have h0 : g 0 = v x := by simp [g]
      have h1 : g 1 = v y := by simp [g]
      rw [h1, h0, sub_zero, div_one] at hslope
      exact hslope.symm
    have hdistξ : dist (x + ξ • (y - x)) x < δ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hξ.1.le]
      rw [dist_eq_norm] at hdy
      calc ξ * ‖y - x‖ ≤ 1 * ‖y - x‖ := mul_le_mul_of_nonneg_right hξ.2.le (norm_nonneg _)
        _ < δ := by simpa using hdy
    have hAξ : ‖A (x + ξ • (y - x)) - A x‖ < ε := by
      simpa [dist_eq_norm] using hA_close (hseg_in y hy ξ (Ioo_subset_Icc_self hξ)) hdistξ
    rw [Real.norm_eq_abs, hvy, innerSL_apply_apply, ← inner_sub_left]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hAξ.le (norm_nonneg _))

omit [CompleteSpace V] in
/-- **Exact nonlinear `B_N^+(ℝ)` gauge invariance of curved Borel parallel-transport scattering:**
any `C¹` positive Borel gauge `G` with `G|_{S²_R} = 1` preserves `borelParallelTransport` on every
admissible curve `c`! -/
theorem borel_gauge_invariance {N : ℕ} {n : ℝ → ℝ} {R : ℝ} {x y : V}
    {A : Fin N → Fin N → V → V} {Φ : Fin N → Fin N → V → ℝ}
    {G : V → Matrix (Fin N) (Fin N) ℝ} {gradG : Fin N → Fin N → V → V}
    {DgradG : Fin N → Fin N → V → V →L[ℝ] V}
    (hx : x ∈ Metric.sphere (0 : V) R) (hy : y ∈ Metric.sphere (0 : V) R)
    (hG : IsC1BorelGaugeOnBall G gradG DgradG R)
    (c : AdmissibleRadialCurve R x y)
    (hM_c : ∀ i j : Fin N, ContinuousOn (fun t => connHiggsMatrix n A Φ c.γ c.γ' t i j)
      (Icc 0 1))
    (hM_u : ∀ t ∈ Icc (0 : ℝ) 1, (connHiggsMatrix n A Φ c.γ c.γ' t).IsUpperTriangular)
    (hMG_c : ∀ i j : Fin N, ContinuousOn
      (fun t => connHiggsMatrix n (gaugeTransformConn G (fun z => borelInv (G z)) gradG A)
        (gaugeTransformHiggs G (fun z => borelInv (G z)) Φ) c.γ c.γ' t i j) (Icc 0 1))
    (hMG_u : ∀ t ∈ Icc (0 : ℝ) 1,
      (connHiggsMatrix n (gaugeTransformConn G (fun z => borelInv (G z)) gradG A)
        (gaugeTransformHiggs G (fun z => borelInv (G z)) Φ) c.γ c.γ' t).IsUpperTriangular) :
    borelParallelTransport n (gaugeTransformConn G (fun z => borelInv (G z)) gradG A)
      (gaugeTransformHiggs G (fun z => borelInv (G z)) Φ) c 1 =
      borelParallelTransport n A Φ c 1 := by
  have hγ_c : ContinuousOn c.γ (Icc 0 1) := fun t ht => (c.hasDeriv t ht).continuousWithinAt
  have hγ_maps : MapsTo c.γ (Icc 0 1) (Metric.closedBall 0 R) := fun t ht =>
    Metric.mem_closedBall.2 (by rw [dist_zero_right]; exact c.in_ball t ht)
  have hGc_t : ∀ i j : Fin N, ContinuousOn (fun t => G (c.γ t) i j) (Icc 0 1) :=
    fun i j => (hG.cont_G i j).comp hγ_c hγ_maps
  have hGd_t : ∀ i j : Fin N, ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun s => G (c.γ s) i j) (inner ℝ (gradG i j (c.γ t)) (c.γ' t)) t := by
    intro i j t ht
    have hγd : HasDerivWithinAt c.γ (c.γ' t) (Icc 0 1) t := c.hasDeriv t (Ioo_subset_Icc_self ht)
    have hcomp :=
      (hG.hasFDeriv_G i j (c.γ t) (hγ_maps (Ioo_subset_Icc_self ht))).comp_hasDerivWithinAt
        t hγd hγ_maps
    simpa [Function.comp_def, innerSL_apply_apply] using hcomp.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hDinv_c : ∀ i j : Fin N, ContinuousOn (fun t => borelDiagInv (G (c.γ t)) i j) (Icc 0 1) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      exact ((hGc_t i i).inv₀ fun t ht => (hG.borelPos (c.γ t) (hγ_maps ht)).2 i |>.ne').congr
        fun t _ => by simp [borelDiagInv]
    · exact (continuousOn_const (c := (0 : ℝ))).congr fun t _ => by
        simp [borelDiagInv, Matrix.diagonal_apply_ne _ hij]
  have hDinv_d : ∀ i j : Fin N, ∀ t ∈ Ioo (0 : ℝ) 1,
      DifferentiableAt ℝ (fun s => borelDiagInv (G (c.γ s)) i j) t := by
    intro i j t ht
    by_cases hij : i = j
    · subst hij
      have h1 := ((hGd_t i i t ht).differentiableAt).inv
        ((hG.borelPos (c.γ t) (hγ_maps (Ioo_subset_Icc_self ht))).2 i |>.ne')
      exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by simp [borelDiagInv])
    · exact (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s => by
          simp [borelDiagInv, Matrix.diagonal_apply_ne _ hij])
  let U : ℝ → Matrix (Fin N) (Fin N) ℝ := fun s => 1 - borelUnipotentPart (G (c.γ s))
  have hU_c : ∀ i j : Fin N, ContinuousOn (fun t => U t i j) (Icc 0 1) := fun i j =>
    continuousOn_const.sub (continuousOn_matrix_mul_b hDinv_c hGc_t i j)
  have hU_d : ∀ i j : Fin N, ∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ (fun s => U s i j) t := by
    intro i j t ht
    have hmul_d : DifferentiableAt ℝ (fun s => (borelDiagInv (G (c.γ s)) * G (c.γ s)) i j) t := by
      have h1 : DifferentiableAt ℝ
          (fun s => ∑ k : Fin N, borelDiagInv (G (c.γ s)) i k * G (c.γ s) k j) t :=
        DifferentiableAt.fun_sum fun k _ => (hDinv_d i k t ht).mul (hGd_t k j t ht).differentiableAt
      exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
        simp [Matrix.mul_apply])
    exact (differentiableAt_const _).sub hmul_d
  have hpow_cd : ∀ k : ℕ,
      (∀ i j : Fin N, ContinuousOn (fun t => (U t ^ k) i j) (Icc 0 1)) ∧
      (∀ i j : Fin N, ∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ (fun s => (U s ^ k) i j) t) := by
    intro k
    induction k with
    | zero =>
      exact ⟨fun _ _ => continuousOn_const, fun _ _ _ _ => differentiableAt_const _⟩
    | succ k ih =>
      refine ⟨fun i j => (continuousOn_matrix_mul_b ih.1 hU_c i j).congr fun t _ => by
          simp [pow_succ],
        fun i j t ht => ?_⟩
      have h1 : DifferentiableAt ℝ (fun s => ∑ m : Fin N, (U s ^ k) i m * U s m j) t :=
        DifferentiableAt.fun_sum fun m _ => (ih.2 i m t ht).mul (hU_d m j t ht)
      exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
        simp [pow_succ, Matrix.mul_apply])
  have hUinv_c : ∀ i j : Fin N,
      ContinuousOn (fun t => unipotentInv (borelUnipotentPart (G (c.γ t))) i j) (Icc 0 1) :=
    fun i j => (continuousOn_finsetSum (Finset.range N) fun k _ => (hpow_cd k).1 i j).congr
      fun t _ => by simp [unipotentInv, U, Matrix.sum_apply]
  have hUinv_d : ∀ i j : Fin N, ∀ t ∈ Ioo (0 : ℝ) 1,
      DifferentiableAt ℝ (fun s => unipotentInv (borelUnipotentPart (G (c.γ s))) i j) t := by
    intro i j t ht
    have h1 : DifferentiableAt ℝ (fun s => ∑ k ∈ Finset.range N, (U s ^ k) i j) t :=
      DifferentiableAt.fun_sum fun k _ => (hpow_cd k).2 i j t ht
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
      simp [unipotentInv, U, Matrix.sum_apply])
  have hGinv_c : ∀ i j : Fin N, ContinuousOn (fun t => borelInv (G (c.γ t)) i j) (Icc 0 1) :=
    fun i j => continuousOn_matrix_mul_b hUinv_c hDinv_c i j
  have hGinv_d : ∀ i j : Fin N, ∀ t ∈ Ioo (0 : ℝ) 1,
      DifferentiableAt ℝ (fun s => borelInv (G (c.γ s)) i j) t := by
    intro i j t ht
    have h1 : DifferentiableAt ℝ (fun s => ∑ k : Fin N,
        unipotentInv (borelUnipotentPart (G (c.γ s))) i k * borelDiagInv (G (c.γ s)) k j) t :=
      DifferentiableAt.fun_sum fun k _ => (hUinv_d i k t ht).mul (hDinv_d k j t ht)
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
      simp [borelInv, Matrix.mul_apply])
  have hW_sol := borelParallelTransport_isSol hM_c hM_u
  obtain ⟨hV_sol, hV1⟩ := nonAbelian_glN_gauge_invariance (G := G)
    (Ginv := fun z => borelInv (G z)) (gradG := gradG) hW_sol hGinv_c
    (fun t ht => ⟨mul_borelInv (hG.borelPos (c.γ t) (hγ_maps ht)),
      borelInv_mul (hG.borelPos (c.γ t) (hγ_maps ht))⟩)
    hGd_t hGinv_d (hG.bdry x hx) (hG.bdry y hy)
  exact (borelParallelTransport_unique hMG_c hMG_u hV_sol ⟨zero_le_one, le_rfl⟩).symm.trans hV1

omit [CompleteSpace V] in
private lemma gaugeTransformConn_id {N : ℕ} {x : V}
    {G Ginv : V → Matrix (Fin N) (Fin N) ℝ}
    {gradG A : Fin N → Fin N → V → V}
    (hG : G x = 1) (hGinv : Ginv x = 1) (hgrad : ∀ k l, gradG k l x = 0) (i j : Fin N) :
    gaugeTransformConn G Ginv gradG A i j x = A i j x := by
  dsimp only [gaugeTransformConn]
  rw [Finset.sum_eq_single i]
  · rw [hGinv, Matrix.one_apply_eq, one_smul, hgrad i j, zero_add, Finset.sum_eq_single j]
    · rw [hG, Matrix.one_apply_eq, one_smul]
    · intro l _ hlj; rw [hG, Matrix.one_apply_ne hlj, zero_smul]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  · intro k _ hki; rw [hGinv, Matrix.one_apply_ne (Ne.symm hki), zero_smul]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

omit [CompleteSpace V] in
/-- Exact cocycle rule `(A^G)^H = A^{G * H}` and `(Φ^G)^H = Φ^{G * H}` for any two invertible
matrix gauges `(G, Ginv)` and `(H, Hinv)` at a point `x`. -/
private lemma glN_gaugeTransform_mul {N : ℕ} {x : V}
    {G Ginv H Hinv : V → Matrix (Fin N) (Fin N) ℝ}
    {gradG gradH : Fin N → Fin N → V → V}
    {A : Fin N → Fin N → V → V} {Φ : Fin N → Fin N → V → ℝ}
    (hGinvG : Ginv x * G x = 1) :
    let GH : V → Matrix (Fin N) (Fin N) ℝ := fun z => G z * H z
    let GHinv : V → Matrix (Fin N) (Fin N) ℝ := fun z => Hinv z * Ginv z
    let gradGH : Fin N → Fin N → V → V :=
      fun i j z => ∑ k : Fin N, (G z i k • gradH k j z + H z k j • gradG i k z)
    (∀ i j : Fin N, gaugeTransformConn H Hinv gradH (gaugeTransformConn G Ginv gradG A) i j x =
      gaugeTransformConn GH GHinv gradGH A i j x) ∧
    (∀ i j : Fin N, gaugeTransformHiggs H Hinv (gaugeTransformHiggs G Ginv Φ) i j x =
      gaugeTransformHiggs GH GHinv Φ i j x) := by
  intro GH GHinv gradGH
  constructor
  · intro i j
    dsimp only [gaugeTransformConn, GH, GHinv, gradGH]
    have hlhs :
        ∑ p : Fin N, Hinv x i p • (gradH p j x + ∑ q : Fin N, H x q j •
          (∑ r : Fin N, Ginv x p r • (gradG r q x + ∑ s : Fin N, G x s q • A r s x))) =
        (∑ p : Fin N, Hinv x i p • gradH p j x) +
        (∑ p : Fin N, ∑ q : Fin N, ∑ r : Fin N,
          (Hinv x i p * H x q j * Ginv x p r) • gradG r q x) +
        (∑ p : Fin N, ∑ q : Fin N, ∑ r : Fin N, ∑ s : Fin N,
          (Hinv x i p * H x q j * Ginv x p r * G x s q) • A r s x) := by
      simp_rw [smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
      simp_rw [smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
      rw [← add_assoc]
      congr 1
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
        Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by
          congr 1; ring
    have h1 : ∑ r : Fin N, (Hinv x * Ginv x) i r •
        (∑ k : Fin N, G x r k • gradH k j x) = ∑ k : Fin N, Hinv x i k • gradH k j x := by
      simp_rw [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_smul]
      congr 1
      have hm : ((Hinv x * Ginv x) * G x) i k = Hinv x i k := by
        rw [Matrix.mul_assoc, hGinvG, Matrix.mul_one]
      simpa [Matrix.mul_apply] using hm
    have h2 : ∑ r : Fin N, (Hinv x * Ginv x) i r •
        (∑ q : Fin N, H x q j • gradG r q x) =
        ∑ p : Fin N, ∑ q : Fin N, ∑ r : Fin N,
          (Hinv x i p * H x q j * Ginv x p r) • gradG r q x := by
      have hs : ∀ r : Fin N, (Hinv x * Ginv x) i r • (∑ q : Fin N, H x q j • gradG r q x) =
          ∑ q : Fin N, ∑ p : Fin N, (Hinv x i p * H x q j * Ginv x p r) • gradG r q x := fun r => by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [smul_smul, Matrix.mul_apply, Finset.sum_mul, Finset.sum_smul]
        refine Finset.sum_congr rfl fun p _ => by congr 1; ring
      simp_rw [hs]
      rw [Finset.sum_comm]
      trans (∑ q : Fin N, ∑ p : Fin N, ∑ r : Fin N,
          (Hinv x i p * H x q j * Ginv x p r) • gradG r q x)
      · exact Finset.sum_congr rfl fun q _ => Finset.sum_comm
      rw [Finset.sum_comm]
    have h3 : ∑ r : Fin N, (Hinv x * Ginv x) i r •
        (∑ s : Fin N, (G x * H x) s j • A r s x) =
        ∑ p : Fin N, ∑ q : Fin N, ∑ r : Fin N, ∑ s : Fin N,
          (Hinv x i p * H x q j * Ginv x p r * G x s q) • A r s x := by
      have hs : ∀ r : Fin N, (Hinv x * Ginv x) i r • (∑ s : Fin N, (G x * H x) s j • A r s x) =
          ∑ s : Fin N, ∑ p : Fin N, ∑ q : Fin N,
            (Hinv x i p * H x q j * Ginv x p r * G x s q) • A r s x := fun r => by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [smul_smul, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul]
        simp_rw [Finset.mul_sum, Finset.sum_smul]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by congr 1; ring
      simp_rw [hs]
      trans (∑ r : Fin N, ∑ p : Fin N, ∑ s : Fin N, ∑ q : Fin N,
          (Hinv x i p * H x q j * Ginv x p r * G x s q) • A r s x)
      · exact Finset.sum_congr rfl fun r _ => Finset.sum_comm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      trans (∑ r : Fin N, ∑ q : Fin N, ∑ s : Fin N,
          (Hinv x i p * H x q j * Ginv x p r * G x s q) • A r s x)
      · exact Finset.sum_congr rfl fun r _ => Finset.sum_comm
      rw [Finset.sum_comm]
    have hrhs :
        ∑ r : Fin N, (Hinv x * Ginv x) i r •
          ((∑ k : Fin N, (G x r k • gradH k j x + H x k j • gradG r k x)) +
            ∑ s : Fin N, (G x * H x) s j • A r s x) =
        (∑ r : Fin N, (Hinv x * Ginv x) i r • (∑ k : Fin N, G x r k • gradH k j x)) +
        (∑ r : Fin N, (Hinv x * Ginv x) i r • (∑ k : Fin N, H x k j • gradG r k x)) +
        (∑ r : Fin N, (Hinv x * Ginv x) i r • (∑ s : Fin N, (G x * H x) s j • A r s x)) := by
      simp_rw [Finset.sum_add_distrib, smul_add, Finset.sum_add_distrib]
    rw [hlhs, hrhs, h1, h2, h3]
  · intro i j
    dsimp only [gaugeTransformHiggs, GH, GHinv]
    have hL : ∑ p : Fin N, ∑ q : Fin N,
        Hinv x i p * (∑ r : Fin N, ∑ s : Fin N, Ginv x p r * Φ r s x * G x s q) * H x q j =
        ∑ p : Fin N, ∑ q : Fin N, ∑ r : Fin N, ∑ s : Fin N,
          Hinv x i p * Ginv x p r * Φ r s x * G x s q * H x q j := by
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => by ring
    have hR : ∑ r : Fin N, ∑ s : Fin N, (Hinv x * Ginv x) i r * Φ r s x * (G x * H x) s j =
        ∑ r : Fin N, ∑ s : Fin N, ∑ p : Fin N, ∑ q : Fin N,
          Hinv x i p * Ginv x p r * Φ r s x * G x s q * H x q j := by
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
      rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => by ring
    rw [hL, hR]
    trans (∑ p : Fin N, ∑ r : Fin N, ∑ q : Fin N, ∑ s : Fin N,
        Hinv x i p * Ginv x p r * Φ r s x * G x s q * H x q j)
    · exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    trans (∑ p : Fin N, ∑ s : Fin N, ∑ q : Fin N,
        Hinv x i p * Ginv x p r * Φ r s x * G x s q * H x q j)
    · exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
    rw [Finset.sum_comm]

omit [CompleteSpace V] in
private lemma gaugeTransformConn_congr_A {N : ℕ} {x : V}
    {G Ginv : V → Matrix (Fin N) (Fin N) ℝ} {gradG : Fin N → Fin N → V → V}
    {A B : Fin N → Fin N → V → V} (hAB : ∀ k l : Fin N, A k l x = B k l x) (i j : Fin N) :
    gaugeTransformConn G Ginv gradG A i j x = gaugeTransformConn G Ginv gradG B i j x := by
  dsimp only [gaugeTransformConn]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1; congr 1
  exact Finset.sum_congr rfl fun l _ => by rw [hAB k l]

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] in
private lemma gaugeTransformHiggs_congr_Φ {N : ℕ} {x : V}
    {G Ginv : V → Matrix (Fin N) (Fin N) ℝ} {Φ Ψ : Fin N → Fin N → V → ℝ}
    (hΦΨ : ∀ k l : Fin N, Φ k l x = Ψ k l x) (i j : Fin N) :
    gaugeTransformHiggs G Ginv Φ i j x = gaugeTransformHiggs G Ginv Ψ i j x := by
  dsimp only [gaugeTransformHiggs]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [hΦΨ k l]

omit [CompleteSpace V] in
/-- Diagonal positive Borel gauge `D(x) = diag(exp(u_i(x)))` built from `C¹` boundary-vanishing
potentials `u_i` with `C¹` gradients `g_i` is `IsC1BorelGaugeOnBall`. -/
private lemma isC1BorelGauge_diagExp {N : ℕ} {R : ℝ}
    {u : Fin N → V → ℝ} {gu : Fin N → V → V} {Dgu : Fin N → V → V →L[ℝ] V}
    (hu_c : ∀ i : Fin N, ContinuousOn (u i) (Metric.closedBall 0 R))
    (hu_b : ∀ i : Fin N, ∀ x ∈ Metric.sphere (0 : V) R, u i x = 0)
    (hu_d : ∀ i : Fin N, ∀ x ∈ Metric.closedBall (0 : V) R,
      HasFDerivWithinAt (u i) (innerSL ℝ (gu i x)) (Metric.closedBall 0 R) x)
    (hgu : ∀ i : Fin N, IsC1VectorFieldOnBall (gu i) (Dgu i) R) :
    let D : V → Matrix (Fin N) (Fin N) ℝ := fun x => Matrix.diagonal fun i => Real.exp (u i x)
    let gradD : Fin N → Fin N → V → V :=
      fun i j x => if i = j then Real.exp (u i x) • gu i x else 0
    ∃ DgradD : Fin N → Fin N → V → V →L[ℝ] V,
      IsC1BorelGaugeOnBall D gradD DgradD R := by
  intro D gradD
  have hcexp : ∀ i : Fin N, ContinuousOn (fun x => Real.exp (u i x)) (Metric.closedBall 0 R) :=
    fun i => Real.continuous_exp.comp_continuousOn (hu_c i)
  have hdexp : ∀ i : Fin N, ∀ x ∈ Metric.closedBall (0 : V) R,
      HasFDerivWithinAt (fun z => Real.exp (u i z))
        (innerSL ℝ (Real.exp (u i x) • gu i x)) (Metric.closedBall 0 R) x := by
    intro i x hx
    rw [map_smul]
    exact (Real.hasDerivAt_exp (u i x)).comp_hasFDerivWithinAt x (hu_d i x hx)
  have hc1_entry : ∀ i j : Fin N,
      ∃ Dg : V → V →L[ℝ] V, IsC1VectorFieldOnBall (gradD i j) Dg R := by
    intro i j
    by_cases hij : i = j
    · subst hij
      obtain ⟨Dg, hDg⟩ := isC1VectorField_smul_b (hcexp i)
        ((hcexp i).smul (hgu i).cont_A) (hdexp i) (hgu i)
      refine ⟨Dg, ?_⟩
      simpa [gradD] using hDg
    · refine ⟨fun _ => 0, fun x _ => ?_, ?_, ?_⟩
      · simpa [gradD, hij] using
          hasFDerivWithinAt_const (𝕜 := ℝ) (0 : V) x (Metric.closedBall 0 R)
      · simpa [gradD, hij] using (continuousOn_const : ContinuousOn (fun _ : V => (0 : V)) _)
      · exact continuousOn_const
  choose DgradD hDgradD using hc1_entry
  refine ⟨DgradD, ?_, ?_, ?_, ?_, hDgradD, ?_⟩
  · intro x _; exact isBorelPos_diagonal fun i => Real.exp_pos _
  · intro x hx; ext i j
    simp [D, Matrix.diagonal_apply, Matrix.one_apply, hu_b i x hx]
  · intro i j
    by_cases hij : i = j
    · subst hij; exact (hcexp i).congr fun x _ => by simp [D]
    · exact (continuousOn_const (c := (0 : ℝ))).congr fun x _ => by
        simp [D, Matrix.diagonal_apply_ne _ hij]
  · intro i j x hx
    by_cases hij : i = j
    · subst hij
      have hfeq : (fun z => D z i i) = fun z => Real.exp (u i z) := by funext z; simp [D]
      rw [hfeq]; simpa [gradD] using hdexp i x hx
    · have hfeq : (fun z => D z i j) = fun _ => 0 := by
        funext z; simp [D, Matrix.diagonal_apply_ne _ hij]
      rw [hfeq]
      simpa [gradD, hij] using hasFDerivWithinAt_const (𝕜 := ℝ) (0 : ℝ) x (Metric.closedBall 0 R)
  · intro x _ i j hij
    have hne : i ≠ j := fun h => by subst h; exact lt_irrefl _ hij
    simp [gradD, hne]

omit [CompleteSpace V] in
/-- Product `U * D` of a `C¹` unipotent gauge and a `C¹` positive Borel gauge is
`IsC1BorelGaugeOnBall`. -/
private lemma isC1BorelGauge_unipotent_mul_borel {N : ℕ} {R : ℝ}
    {U D : V → Matrix (Fin N) (Fin N) ℝ}
    {gradU gradD : Fin N → Fin N → V → V}
    {DgradU DgradD : Fin N → Fin N → V → V →L[ℝ] V}
    (hU : IsC1UnipotentGaugeOnBall U gradU DgradU R)
    (hD : IsC1BorelGaugeOnBall D gradD DgradD R) :
    let G : V → Matrix (Fin N) (Fin N) ℝ := fun x => U x * D x
    let gradG : Fin N → Fin N → V → V :=
      fun i j x => ∑ k : Fin N, (U x i k • gradD k j x + D x k j • gradU i k x)
    ∃ DgradG : Fin N → Fin N → V → V →L[ℝ] V,
      IsC1BorelGaugeOnBall G gradG DgradG R := by
  intro G gradG
  have hc1 : ∀ i j : Fin N, ∃ Dg : V → V →L[ℝ] V, IsC1VectorFieldOnBall (gradG i j) Dg R := by
    intro i j
    refine isC1VectorField_sum_b Finset.univ fun k _ => ?_
    obtain ⟨D1, hD1⟩ := isC1VectorField_smul_b (hU.cont_G i k) (hU.c1_gradG i k).cont_A
      (hU.hasFDeriv_G i k) (hD.c1_gradG k j)
    obtain ⟨D2, hD2⟩ := isC1VectorField_smul_b (hD.cont_G k j) (hD.c1_gradG k j).cont_A
      (hD.hasFDeriv_G k j) (hU.c1_gradG i k)
    exact ⟨fun x => D1 x + D2 x,
      ⟨fun x hx => (hD1.hasFDeriv x hx).add (hD2.hasFDeriv x hx),
       hD1.cont_A.add hD2.cont_A, hD1.cont_DA.add hD2.cont_DA⟩⟩
  choose DgradG hDgradG using hc1
  refine ⟨DgradG, ?_, ?_, ?_, ?_, hDgradG, ?_⟩
  · intro x hx
    exact isBorelPos_mul (isBorelPos_of_isUnipotent (hU.unipotent x hx)) (hD.borelPos x hx)
  · intro x hx; simp [G, hU.bdry x hx, hD.bdry x hx]
  · intro i j
    exact (continuousOn_finsetSum Finset.univ fun k _ =>
      (hU.cont_G i k).mul (hD.cont_G k j)).congr fun x _ => by simp [G, Matrix.mul_apply]
  · intro i j x hx
    have hsum := HasFDerivWithinAt.fun_sum (u := Finset.univ)
      (A := fun (k : Fin N) z => U z i k * D z k j)
      (A' := fun k : Fin N => innerSL ℝ (U x i k • gradD k j x + D x k j • gradU i k x))
      fun k _ => by
        have hm := (hU.hasFDeriv_G i k x hx).fun_mul (hD.hasFDeriv_G k j x hx)
        convert hm using 1
        ext w
        simp only [add_apply, smul_apply, innerSL_apply_apply, inner_add_left, inner_smul_left,
          conj_trivial, smul_eq_mul]
    have heq : (fun z => (U z * D z) i j) = fun z => ∑ k : Fin N, U z i k * D z k j := by
      funext z; simp [Matrix.mul_apply]
    rw [show (fun z => G z i j) = fun z => (U z * D z) i j from rfl, heq]
    convert hsum using 1
    ext w
    simp only [gradG, FunLike.coe_sum, Finset.sum_apply, innerSL_apply_apply, sum_inner]
  · intro x hx i j hij
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hki : k.val < i.val
    · rw [(hU.unipotent x hx).2 i k hki, zero_smul, zero_add,
        hU.strictUpper_gradG x hx i k hki.le, smul_zero]
    · push Not at hki
      have hjk : j.val < k.val := by omega
      rw [hD.upper_gradG x hx k j hjk, smul_zero, zero_add,
        (hD.borelPos x hx).1 hjk, zero_smul]

omit [CompleteSpace V] in
private lemma borelInv_eq_of_mul_eq_one {N : ℕ} {G H : Matrix (Fin N) (Fin N) ℝ}
    (hG : IsBorelPosMatrix G) (hHG : H * G = 1) : borelInv G = H := by
  calc borelInv G = 1 * borelInv G := (Matrix.one_mul _).symm
    _ = (H * G) * borelInv G := by rw [hHG]
    _ = H * (G * borelInv G) := Matrix.mul_assoc _ _ _
    _ = H := by rw [mul_borelInv hG, Matrix.mul_one]

omit [CompleteSpace V] in
private lemma gaugeTransform_add_central {N : ℕ} {x : V}
    {U Uinv : V → Matrix (Fin N) (Fin N) ℝ} {gradU : Fin N → Fin N → V → V}
    {A : Fin N → Fin N → V → V} {Φ : Fin N → Fin N → V → ℝ}
    {a : V → V} {φ : V → ℝ}
    (hUinvU : Uinv x * U x = 1)
    (hA_u : ∀ i j : Fin N, j.val < i.val → A i j x = 0)
    (hΦ_u : ∀ i j : Fin N, j.val < i.val → Φ i j x = 0)
    (hdiag : ∀ i : Fin N, A i i x = a x ∧ Φ i i x = φ x) :
    (∀ i j : Fin N, gaugeTransformConn U Uinv gradU A i j x =
      (if i = j then a x else 0) +
        gaugeTransformConn U Uinv gradU (strictUpperConn A) i j x) ∧
    (∀ i j : Fin N, gaugeTransformHiggs U Uinv Φ i j x =
      (if i = j then φ x else 0) +
        gaugeTransformHiggs U Uinv (strictUpperHiggs Φ) i j x) := by
  have hAsplit : ∀ k l : Fin N, A k l x = (if k = l then a x else 0) + strictUpperConn A k l x := by
    intro k l
    rcases lt_trichotomy k l with hlt | rfl | hgt
    · simp [strictUpperConn, hlt, ne_of_lt hlt]
    · simp [strictUpperConn, (hdiag k).1]
    · simp [strictUpperConn, not_lt.2 hgt.le, ne_of_gt hgt, hA_u k l hgt]
  have hΦsplit : ∀ k l : Fin N,
      Φ k l x = (if k = l then φ x else 0) + strictUpperHiggs Φ k l x := by
    intro k l
    rcases lt_trichotomy k l with hlt | rfl | hgt
    · simp [strictUpperHiggs, hlt, ne_of_lt hlt]
    · simp [strictUpperHiggs, (hdiag k).2]
    · simp [strictUpperHiggs, not_lt.2 hgt.le, ne_of_gt hgt, hΦ_u k l hgt]
  constructor
  · intro i j
    dsimp only [gaugeTransformConn]
    simp_rw [hAsplit, smul_add, Finset.sum_add_distrib]
    simp_rw [smul_add, Finset.sum_add_distrib]
    have hc : ∑ k : Fin N, Uinv x i k • (∑ l : Fin N, U x l j • (if k = l then a x else 0)) =
        if i = j then a x else 0 := by
      have h1 : ∀ k : Fin N, (∑ l : Fin N, U x l j • (if k = l then a x else 0)) =
          U x k j • a x := fun k => by
        rw [Finset.sum_eq_single k]
        · simp
        · intro l _ hlk; simp [Ne.symm hlk]
        · intro hk; exact (hk (Finset.mem_univ k)).elim
      simp_rw [h1, smul_smul]
      rw [← Finset.sum_smul]
      have hmul : (Uinv x * U x) i j = (1 : Matrix (Fin N) (Fin N) ℝ) i j := by rw [hUinvU]
      simpa [Matrix.mul_apply, Matrix.one_apply] using congrArg (· • a x) hmul
    rw [hc]; abel
  · intro i j
    dsimp only [gaugeTransformHiggs]
    simp_rw [hΦsplit, mul_add, add_mul, Finset.sum_add_distrib]
    congr 1
    have h1 : ∀ k : Fin N, (∑ l : Fin N, Uinv x i k * (if k = l then φ x else 0) * U x l j) =
        (Uinv x i k * U x k j) * φ x := fun k => by
      rw [Finset.sum_eq_single k]
      · simp; ring
      · intro l _ hlk; simp [Ne.symm hlk]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    simp_rw [h1, ← Finset.sum_mul]
    have hmul : (Uinv x * U x) i j = (1 : Matrix (Fin N) (Fin N) ℝ) i j := by rw [hUinvU]
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrArg (· * φ x) hmul

omit [CompleteSpace V] in
private lemma strictUpperConn_isC1 {N : ℕ} {R : ℝ}
    {A : Fin N → Fin N → V → V} {DA : Fin N → Fin N → V → V →L[ℝ] V}
    (hA : ∀ i j : Fin N, IsC1VectorFieldOnBall (A i j) (DA i j) R) :
    ∀ i j : Fin N, ∃ D : V → V →L[ℝ] V, IsC1VectorFieldOnBall (strictUpperConn A i j) D R := by
  intro i j
  by_cases hij : i < j
  · have heq : strictUpperConn A i j = A i j := funext fun x => by simp [strictUpperConn, hij]
    rw [heq]; exact ⟨DA i j, hA i j⟩
  · have heq : strictUpperConn A i j = fun _ => 0 := funext fun x => by simp [strictUpperConn, hij]
    rw [heq]
    exact ⟨fun _ => 0,
      fun x _ => hasFDerivWithinAt_const (𝕜 := ℝ) (0 : V) x (Metric.closedBall 0 R),
      continuousOn_const, continuousOn_const⟩

omit [InnerProductSpace ℝ V] [CompleteSpace V] in
private lemma strictUpperHiggs_cont {N : ℕ} {s : Set V}
    {Φ : Fin N → Fin N → V → ℝ} (hΦ : ∀ i j : Fin N, ContinuousOn (Φ i j) s) :
    ∀ i j : Fin N, ContinuousOn (strictUpperHiggs Φ i j) s := by
  intro i j
  by_cases hij : i < j
  · exact (hΦ i j).congr fun x _ => by simp [strictUpperHiggs, hij]
  · exact (continuousOn_const (c := (0 : ℝ))).congr fun x _ => by simp [strictUpperHiggs, hij]

/-- **CROWN JEWEL 1 — Global 3D Arbitrary-Amplitude Full Nonlinear Positive Borel `B_N^+(ℝ)`
Non-Abelian Connection & Higgs Scattering Rigidity:**
For ANY matrix dimension `N : ℕ`, ANY `C²` simple Herglotz radial refractive index `n` on `[0, R]`
(arbitrary amplitude, non-near-flat), ANY upper-triangular `C¹` connection + continuous Higgs
`(A₁, Φ₁)` with equal diagonals `(a₁, φ₁)`, and **ANY COMPLETELY ARBITRARY upper-triangular Borel
`(A₂, Φ₂)`** (its `N` diagonal connections `A₂ i i` and Higgs fields `Φ₂ i i` need NOT be equal!):
if their nonlinear Borel parallel-transport scattering matrices coincide along every minimizing
`C¹` curve in `(B_R, g₀)`, then there exists a **global `C¹` positive Borel gauge
`G : E3 → B_N^+(ℝ)`** (`IsC1BorelGaugeOnBall G gradG DgradG R`, `G|_{S²_R} = 1`, with non-constant
positive determinant `det(G(x)) = ∏ i, G(x)_{ii} > 0`) achieving exact nonlinear gauge equivalence
`A₂ = G⁻¹ dG + G⁻¹ A₁ G` and `Φ₂ = G⁻¹ Φ₁ G` everywhere on `Metric.closedBall 0 R`! -/
theorem curved_herglotz_nonlinear_borel_rigidity_3D {N : ℕ} {n : ℝ → ℝ} {R : ℝ}
    {A₁ A₂ : Fin N → Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {DA₁ DA₂ : Fin N → Fin N → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    {Φ₁ Φ₂ : Fin N → Fin N → EuclideanSpace ℝ (Fin 3) → ℝ}
    {a₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {φ₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hR : 0 < R) (hH : IsC2SimpleHerglotzRadial n R)
    (hA₁ : ∀ i j : Fin N, IsC1VectorFieldOnBall (A₁ i j) (DA₁ i j) R)
    (hA₂ : ∀ i j : Fin N, IsC1VectorFieldOnBall (A₂ i j) (DA₂ i j) R)
    (hΦ₁ : ∀ i j : Fin N, ContinuousOn (Φ₁ i j) (Metric.closedBall 0 R))
    (hΦ₂ : ∀ i j : Fin N, ContinuousOn (Φ₂ i j) (Metric.closedBall 0 R))
    (hu₁ : IsUpperTriangularField A₁ Φ₁ (Metric.closedBall 0 R))
    (hu₂ : IsUpperTriangularField A₂ Φ₂ (Metric.closedBall 0 R))
    (hdiag₁ : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, ∀ i : Fin N,
      A₁ i i x = a₁ x ∧ Φ₁ i i x = φ₁ x)
    (hscat : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen n c.γ c.γ' = radialBdryDist n R x y →
        borelParallelTransport n A₁ Φ₁ c 1 = borelParallelTransport n A₂ Φ₂ c 1) :
    ∃ (G : EuclideanSpace ℝ (Fin 3) → Matrix (Fin N) (Fin N) ℝ)
      (gradG : Fin N → Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (DgradG : Fin N → Fin N → EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)),
      IsC1BorelGaugeOnBall G gradG DgradG R ∧
      (∀ i j : Fin N, ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
        gaugeTransformConn G (fun z => borelInv (G z)) gradG A₁ i j x = A₂ i j x) ∧
      (∀ i j : Fin N, ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
        gaugeTransformHiggs G (fun z => borelInv (G z)) Φ₁ i j x = Φ₂ i j x) := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  by_cases hN0 : N = 0
  · subst hN0
    refine ⟨fun _ => 1, fun _ _ _ => 0, fun _ _ _ => 0,
      ⟨fun _ _ => isBorelPos_one, fun _ _ => rfl, fun i => i.elim0, fun i => i.elim0,
       fun i => i.elim0, fun _ _ i => i.elim0⟩,
      fun i => i.elim0, fun i => i.elim0⟩
  have hNpos : 0 < N := Nat.pos_of_ne_zero hN0
  let i0 : Fin N := ⟨0, hNpos⟩
  have hdiag_rig := curved_herglotz_borel_diagonal_rigidity_3D hR hH hA₁ hA₂ hΦ₁ hΦ₂ hscat
  have hu_ex : ∀ i : Fin N, ∃ u : E3 → ℝ,
      ContinuousOn u (Metric.closedBall 0 R) ∧
      (∀ x ∈ Metric.sphere (0 : E3) R, u x = 0) ∧
      (∀ x ∈ Metric.closedBall (0 : E3) R,
        HasFDerivWithinAt u (innerSL ℝ (A₂ i i x - A₁ i i x)) (Metric.closedBall 0 R) x) := by
    intro i
    obtain ⟨u, huc, hub, hud⟩ := (hdiag_rig i).2.1
    exact ⟨u, huc, hub, hasFDerivWithinAt_closedBall_of_ball_b huc
      ((hA₂ i i).cont_A.sub (hA₁ i i).cont_A) hud⟩
  choose u hu_c hu_b hu_d using hu_ex
  have hgu_c1 : ∀ i : Fin N,
      IsC1VectorFieldOnBall (fun x => A₂ i i x - A₁ i i x) (fun x => DA₂ i i x - DA₁ i i x) R :=
    fun i => ⟨fun x hx => ((hA₂ i i).hasFDeriv x hx).sub ((hA₁ i i).hasFDeriv x hx),
      (hA₂ i i).cont_A.sub (hA₁ i i).cont_A, (hA₂ i i).cont_DA.sub (hA₁ i i).cont_DA⟩
  let D : E3 → Matrix (Fin N) (Fin N) ℝ := fun x => Matrix.diagonal fun i => Real.exp (u i x)
  let gradD : Fin N → Fin N → E3 → E3 :=
    fun i j x => if i = j then Real.exp (u i x) • (A₂ i i x - A₁ i i x) else 0
  obtain ⟨DgradD, hD_gauge⟩ := isC1BorelGauge_diagExp hu_c hu_b hu_d hgu_c1
  let Dinv : E3 → Matrix (Fin N) (Fin N) ℝ :=
    fun x => Matrix.diagonal fun i => Real.exp (-(u i x))
  let gradDinv : Fin N → Fin N → E3 → E3 :=
    fun i j x => if i = j then Real.exp (-(u i x)) • (-(A₂ i i x - A₁ i i x)) else 0
  have hgu_neg : ∀ i : Fin N,
      IsC1VectorFieldOnBall (fun x => -(A₂ i i x - A₁ i i x))
        (fun x => -(DA₂ i i x - DA₁ i i x)) R :=
    fun i => ⟨fun x hx => ((hgu_c1 i).hasFDeriv x hx).neg,
      (hgu_c1 i).cont_A.neg, (hgu_c1 i).cont_DA.neg⟩
  obtain ⟨DgradDinv, hDinv_gauge⟩ := isC1BorelGauge_diagExp (fun i => (hu_c i).neg)
    (fun i x hx => by simp [hu_b i x hx])
    (fun i x hx => by rw [map_neg]; exact (hu_d i x hx).neg)
    hgu_neg
  have hDDinv : ∀ x : E3, D x * Dinv x = 1 ∧ Dinv x * D x = 1 := fun x => by
    constructor
    · ext i j
      simp only [D, Dinv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs with h
      · rw [← Real.exp_add]; simp
      · rfl
    · ext i j
      simp only [D, Dinv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs with h
      · rw [← Real.exp_add]; simp
      · rfl
  have hborelInv_D : ∀ x : E3, borelInv (D x) = Dinv x := fun x =>
    borelInv_eq_of_mul_eq_one (isBorelPos_diagonal fun i => Real.exp_pos _) (hDDinv x).2
  have hborelInv_Dinv : ∀ x : E3, borelInv (Dinv x) = D x := fun x =>
    borelInv_eq_of_mul_eq_one (isBorelPos_diagonal fun i => Real.exp_pos _) (hDDinv x).1
  -- Gauge-transform `(A₂, Φ₂)` by `Dinv` so its diagonals match `(a₁, φ₁)` identically!
  let A₂' := gaugeTransformConn Dinv (fun z => borelInv (Dinv z)) gradDinv A₂
  let Φ₂' := gaugeTransformHiggs Dinv (fun z => borelInv (Dinv z)) Φ₂
  have hA₂'_eq : ∀ i j : Fin N, ∀ x : E3,
      A₂' i j x = (if i = j then A₁ i i x else Real.exp (u i x - u j x) • A₂ i j x) := by
    intro i j x
    dsimp only [A₂', gaugeTransformConn]
    rw [hborelInv_Dinv x, Finset.sum_eq_single i]
    · simp only [D, Dinv, gradDinv, Matrix.diagonal_apply_eq]
      rw [Finset.sum_eq_single j]
      · simp only [Matrix.diagonal_apply_eq]
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte, smul_add, smul_smul, ← Real.exp_add, add_neg_cancel,
            Real.exp_zero, one_smul]
          abel
        · simp only [hij, ↓reduceIte, zero_add, smul_smul, ← Real.exp_add, sub_eq_add_neg]
      · intro l _ hlj; simp [Matrix.diagonal_apply_ne _ hlj]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    · intro k _ hki; simp [D, hki.symm]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hΦ₂'_eq : ∀ i j : Fin N, ∀ x : E3,
      Φ₂' i j x = Real.exp (u i x - u j x) * Φ₂ i j x := by
    intro i j x
    dsimp only [Φ₂', gaugeTransformHiggs]
    rw [hborelInv_Dinv x, Finset.sum_eq_single i]
    · simp only [D, Dinv, Matrix.diagonal_apply_eq]
      rw [Finset.sum_eq_single j]
      · simp only [Matrix.diagonal_apply_eq]
        rw [mul_assoc, mul_comm (Φ₂ i j x), ← mul_assoc, ← Real.exp_add, sub_eq_add_neg]
      · intro l _ hlj; simp [Matrix.diagonal_apply_ne _ hlj]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    · intro k _ hki
      exact Finset.sum_eq_zero fun l _ => by simp [D, hki.symm]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hA₂'_c1 : ∀ i j : Fin N, ∃ D2 : E3 → E3 →L[ℝ] E3, IsC1VectorFieldOnBall (A₂' i j) D2 R := by
    intro i j
    by_cases hij : i = j
    · subst hij
      refine ⟨DA₁ i i, ?_⟩
      exact ⟨fun x hx => ((hA₁ i i).hasFDeriv x hx).congr
          (fun z _ => by simp [hA₂'_eq i i z]) (by simp [hA₂'_eq i i x]),
        (hA₁ i i).cont_A.congr fun x _ => by simp [hA₂'_eq i i x],
        (hA₁ i i).cont_DA⟩
    · have hexp_c : ContinuousOn (fun x => Real.exp (u i x - u j x)) (Metric.closedBall 0 R) :=
        Real.continuous_exp.comp_continuousOn ((hu_c i).sub (hu_c j))
      let gdiff : E3 → E3 := fun x => (A₂ i i x - A₁ i i x) - (A₂ j j x - A₁ j j x)
      have hexp_d : ∀ x ∈ Metric.closedBall (0 : E3) R,
          HasFDerivWithinAt (fun z => Real.exp (u i z - u j z))
            (innerSL ℝ (Real.exp (u i x - u j x) • gdiff x)) (Metric.closedBall 0 R) x := by
        intro x hx
        dsimp only [gdiff]
        rw [map_smul, map_sub]
        exact (Real.hasDerivAt_exp (u i x - u j x)).comp_hasFDerivWithinAt x
          ((hu_d i x hx).sub (hu_d j x hx))
      obtain ⟨D2, hD2⟩ := isC1VectorField_smul_b hexp_c
        (hexp_c.smul ((hgu_c1 i).cont_A.sub (hgu_c1 j).cont_A)) hexp_d (hA₂ i j)
      refine ⟨D2, ?_⟩
      exact ⟨fun x hx => (hD2.hasFDeriv x hx).congr
          (fun z _ => by simp [hA₂'_eq i j z, hij]) (by simp [hA₂'_eq i j x, hij]),
        hD2.cont_A.congr fun x _ => by simp [hA₂'_eq i j x, hij],
        hD2.cont_DA⟩
  choose DA₂' hDA₂' using hA₂'_c1
  have hΦ₂'_c : ∀ i j : Fin N, ContinuousOn (Φ₂' i j) (Metric.closedBall 0 R) := fun i j =>
    ((Real.continuous_exp.comp_continuousOn ((hu_c i).sub (hu_c j))).mul (hΦ₂ i j)).congr
      fun x _ => hΦ₂'_eq i j x
  have hu₂' : IsUpperTriangularField A₂' Φ₂' (Metric.closedBall 0 R) := by
    intro x hx i j hij
    obtain ⟨hA0, hΦ0⟩ := hu₂ x hx i j hij
    have hne : i ≠ j := fun h => by subst h; exact lt_irrefl _ hij
    simp [hA₂'_eq i j x, hne, hA0, hΦ₂'_eq i j x, hΦ0]
  have hdiag₂' : ∀ x ∈ Metric.closedBall (0 : E3) R, ∀ i : Fin N,
      A₂' i i x = a₁ x ∧ Φ₂' i i x = φ₁ x := by
    intro x hx i
    simp only [hA₂'_eq i i x, ↓reduceIte, hΦ₂'_eq i i x, sub_self, Real.exp_zero, one_mul,
      (hdiag_rig i).1 x hx]
    exact hdiag₁ x hx i
  -- Apply D20 to the strictly upper-triangular parts of `(A₁, Φ₁)` and `(A₂', Φ₂')`!
  choose DsA₁ hDsA₁ using strictUpperConn_isC1 hA₁
  choose DsA₂' hDsA₂' using strictUpperConn_isC1 hDA₂'
  have hsΦ₁_c := strictUpperHiggs_cont hΦ₁
  have hsΦ₂'_c := strictUpperHiggs_cont hΦ₂'_c
  have hsu₁ : IsStrictlyUpperTriangularField (strictUpperConn A₁) (strictUpperHiggs Φ₁)
      (Metric.closedBall 0 R) := fun _ _ i j hij => by
    have hnot : ¬(i < j) := not_lt.2 hij
    simp [strictUpperConn, strictUpperHiggs, hnot]
  have hsu₂' : IsStrictlyUpperTriangularField (strictUpperConn A₂') (strictUpperHiggs Φ₂')
      (Metric.closedBall 0 R) := fun _ _ i j hij => by
    have hnot : ¬(i < j) := not_lt.2 hij
    simp [strictUpperConn, strictUpperHiggs, hnot]
  have huscat : ∀ x ∈ Metric.sphere (0 : E3) R, ∀ y ∈ Metric.sphere (0 : E3) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen n c.γ c.γ' = radialBdryDist n R x y →
        unipotentParallelTransport n (strictUpperConn A₁) (strictUpperHiggs Φ₁) c 1 =
          unipotentParallelTransport n (strictUpperConn A₂') (strictUpperHiggs Φ₂') c 1 := by
    intro x hx y hy c hmin
    have hγ_c : ContinuousOn c.γ (Icc 0 1) := fun t ht => (c.hasDeriv t ht).continuousWithinAt
    have hγ_maps : MapsTo c.γ (Icc 0 1) (Metric.closedBall 0 R) := fun t ht =>
      Metric.mem_closedBall.2 (by rw [dist_zero_right]; exact c.in_ball t ht)
    have hM₁_c := connHiggsMatrix_cont_of_ball hH.simple.cont hA₁ hΦ₁ c
    have hM₂_c := connHiggsMatrix_cont_of_ball hH.simple.cont hA₂ hΦ₂ c
    have hM₂'_c := connHiggsMatrix_cont_of_ball hH.simple.cont hDA₂' hΦ₂'_c c
    have hM₁_u : ∀ t ∈ Icc (0 : ℝ) 1, (connHiggsMatrix n A₁ Φ₁ c.γ c.γ' t).IsUpperTriangular :=
      fun t ht i j hij => by
        obtain ⟨hA0, hΦ0⟩ := hu₁ (c.γ t) (hγ_maps ht) i j hij
        simp [connHiggsMatrix, hA0, hΦ0]
    have hM₂_u : ∀ t ∈ Icc (0 : ℝ) 1, (connHiggsMatrix n A₂ Φ₂ c.γ c.γ' t).IsUpperTriangular :=
      fun t ht i j hij => by
        obtain ⟨hA0, hΦ0⟩ := hu₂ (c.γ t) (hγ_maps ht) i j hij
        simp [connHiggsMatrix, hA0, hΦ0]
    have hM₂'_u : ∀ t ∈ Icc (0 : ℝ) 1, (connHiggsMatrix n A₂' Φ₂' c.γ c.γ' t).IsUpperTriangular :=
      fun t ht i j hij => by
        obtain ⟨hA0, hΦ0⟩ := hu₂' (c.γ t) (hγ_maps ht) i j hij
        simp [connHiggsMatrix, hA0, hΦ0]
    have hW_eq : borelParallelTransport n A₁ Φ₁ c 1 = borelParallelTransport n A₂' Φ₂' c 1 :=
      (hscat x hx y hy c hmin).trans
        (borel_gauge_invariance hx hy hDinv_gauge c hM₂_c hM₂_u hM₂'_c hM₂'_u).symm
    have hθ_c : ContinuousOn (fun t => inner ℝ (a₁ (c.γ t)) (c.γ' t) +
        φ₁ (c.γ t) * n ‖c.γ t‖ * ‖c.γ' t‖) (Icc 0 1) :=
      (hM₁_c i0 i0).congr fun t ht => by
        obtain ⟨hA0, hΦ0⟩ := hdiag₁ (c.γ t) (hγ_maps ht) i0
        simp [connHiggsMatrix, hA0, hΦ0]
    rw [borelParallelTransport_eq_central_smul_unipotent hM₁_c hM₁_u
          (fun t ht => hdiag₁ (c.γ t) (hγ_maps ht)) hθ_c ⟨zero_le_one, le_rfl⟩,
        borelParallelTransport_eq_central_smul_unipotent hM₂'_c hM₂'_u
          (fun t ht => hdiag₂' (c.γ t) (hγ_maps ht)) hθ_c ⟨zero_le_one, le_rfl⟩] at hW_eq
    exact smul_right_injective _ (Real.exp_pos _).ne' hW_eq
  obtain ⟨U, gradU, DgradU, hU_gauge, hU_A, hU_Φ⟩ :=
    curved_herglotz_nonlinear_unipotent_nonAbelian_rigidity_3D hR hH hDsA₁ hDsA₂'
      hsΦ₁_c hsΦ₂'_c hsu₁ hsu₂' huscat
  -- Compose `G = U * D` (`IsC1BorelGaugeOnBall`), achieving `A₁^G = A₂` and `Φ₁^G = Φ₂`!
  let G : E3 → Matrix (Fin N) (Fin N) ℝ := fun x => U x * D x
  let gradG : Fin N → Fin N → E3 → E3 :=
    fun i j x => ∑ k : Fin N, (U x i k • gradD k j x + D x k j • gradU i k x)
  obtain ⟨DgradG, hG_gauge⟩ := isC1BorelGauge_unipotent_mul_borel hU_gauge hD_gauge
  refine ⟨G, gradG, DgradG, hG_gauge, ?_, ?_⟩
  · intro i j x hx
    have hUinvU : unipotentInv (U x) * U x = 1 := unipotentInv_mul (hU_gauge.unipotent x hx)
    have hGinv_eq : borelInv (G x) = Dinv x * unipotentInv (U x) := by
      refine borelInv_eq_of_mul_eq_one (hG_gauge.borelPos x hx) ?_
      calc (Dinv x * unipotentInv (U x)) * (U x * D x)
          = Dinv x * ((unipotentInv (U x) * U x) * D x) := by simp only [Matrix.mul_assoc]
        _ = Dinv x * D x := by rw [hUinvU, Matrix.one_mul]
        _ = 1 := (hDDinv x).2
    have hA1U : ∀ p q : Fin N,
        gaugeTransformConn U (fun z => unipotentInv (U z)) gradU A₁ p q x = A₂' p q x := by
      intro p q
      obtain ⟨hsplit, -⟩ := gaugeTransform_add_central (U := U)
        (Uinv := fun z => unipotentInv (U z)) (gradU := gradU) (A := A₁) (Φ := Φ₁) hUinvU
        (fun a b hab => (hu₁ x hx a b hab).1) (fun a b hab => (hu₁ x hx a b hab).2) (hdiag₁ x hx)
      rw [hsplit p q, hU_A p q x hx]
      rcases lt_trichotomy p q with hlt | rfl | hgt
      · simp [strictUpperConn, hlt, ne_of_lt hlt]
      · simp [strictUpperConn, (hdiag₂' x hx p).1]
      · simp [strictUpperConn, not_lt.2 hgt.le, ne_of_gt hgt, (hu₂' x hx p q hgt).1]
    have hcoc1 := (glN_gaugeTransform_mul (x := x) (G := U) (Ginv := fun z => unipotentInv (U z))
      (H := D) (Hinv := Dinv) (gradG := gradU) (gradH := gradD) (A := A₁) (Φ := Φ₁) hUinvU).1 i j
    have hcoc2 := (glN_gaugeTransform_mul (x := x) (G := Dinv) (Ginv := D)
      (H := D) (Hinv := Dinv) (gradG := gradDinv) (gradH := gradD) (A := A₂) (Φ := Φ₂)
      (hDDinv x).1).1 i j
    have hA2'_D : gaugeTransformConn D Dinv gradD A₂' i j x = A₂ i j x := by
      have hA2'eq : ∀ p q : Fin N, A₂' p q x = gaugeTransformConn Dinv D gradDinv A₂ p q x := by
        intro p q; dsimp only [A₂', gaugeTransformConn]; rw [hborelInv_Dinv x]
      rw [gaugeTransformConn_congr_A hA2'eq i j, hcoc2]
      have hgrad0 : ∀ k l : Fin N,
          ∑ m : Fin N, (Dinv x k m • gradD m l x + D x m l • gradDinv k m x) = 0 := by
        intro k l
        by_cases hkl : k = l
        · subst hkl
          rw [Finset.sum_eq_single k]
          · simp only [D, Dinv, gradD, gradDinv, Matrix.diagonal_apply_eq, ↓reduceIte,
              smul_smul, ← Real.exp_add, neg_add_cancel, add_neg_cancel, Real.exp_zero, one_smul,
              smul_neg, add_neg_cancel]
          · intro m _ hmk; simp [D, Dinv, hmk.symm, hmk]
          · intro hk; exact (hk (Finset.mem_univ k)).elim
        · refine Finset.sum_eq_zero fun m _ => ?_
          by_cases hkm : k = m
          · subst hkm; simp [D, gradD, gradDinv, hkl]
          · simp [Dinv, gradDinv, hkm]
      exact gaugeTransformConn_id (G := fun z => Dinv z * D z) (Ginv := fun z => Dinv z * D z)
        (hDDinv x).2 (hDDinv x).2 hgrad0 i j
    have hstep1 : gaugeTransformConn G (fun z => borelInv (G z)) gradG A₁ i j x =
        gaugeTransformConn D Dinv gradD
          (gaugeTransformConn U (fun z => unipotentInv (U z)) gradU A₁) i j x := by
      rw [hcoc1]
      dsimp only [gaugeTransformConn, G, gradG]
      rw [hGinv_eq]
    rw [hstep1, gaugeTransformConn_congr_A hA1U i j, hA2'_D]
  · intro i j x hx
    have hUinvU : unipotentInv (U x) * U x = 1 := unipotentInv_mul (hU_gauge.unipotent x hx)
    have hGinv_eq : borelInv (G x) = Dinv x * unipotentInv (U x) := by
      refine borelInv_eq_of_mul_eq_one (hG_gauge.borelPos x hx) ?_
      calc (Dinv x * unipotentInv (U x)) * (U x * D x)
          = Dinv x * ((unipotentInv (U x) * U x) * D x) := by simp only [Matrix.mul_assoc]
        _ = Dinv x * D x := by rw [hUinvU, Matrix.one_mul]
        _ = 1 := (hDDinv x).2
    have hΦ1U : ∀ p q : Fin N,
        gaugeTransformHiggs U (fun z => unipotentInv (U z)) Φ₁ p q x = Φ₂' p q x := by
      intro p q
      obtain ⟨-, hsplit⟩ := gaugeTransform_add_central (U := U)
        (Uinv := fun z => unipotentInv (U z)) (gradU := gradU) (A := A₁) (Φ := Φ₁) hUinvU
        (fun a b hab => (hu₁ x hx a b hab).1) (fun a b hab => (hu₁ x hx a b hab).2) (hdiag₁ x hx)
      rw [hsplit p q, hU_Φ p q x hx]
      rcases lt_trichotomy p q with hlt | rfl | hgt
      · simp [strictUpperHiggs, hlt, ne_of_lt hlt]
      · simp [strictUpperHiggs, (hdiag₂' x hx p).2]
      · simp [strictUpperHiggs, not_lt.2 hgt.le, ne_of_gt hgt, (hu₂' x hx p q hgt).2]
    have hcoc1 := (glN_gaugeTransform_mul (x := x) (G := U) (Ginv := fun z => unipotentInv (U z))
      (H := D) (Hinv := Dinv) (gradG := gradU) (gradH := gradD) (A := A₁) (Φ := Φ₁) hUinvU).2 i j
    have hstep1 : gaugeTransformHiggs G (fun z => borelInv (G z)) Φ₁ i j x =
        gaugeTransformHiggs D Dinv (gaugeTransformHiggs U (fun z => unipotentInv (U z)) Φ₁)
          i j x := by
      rw [hcoc1]
      dsimp only [gaugeTransformHiggs, G]
      rw [hGinv_eq]
    rw [hstep1, gaugeTransformHiggs_congr_Φ hΦ1U i j]
    dsimp only [gaugeTransformHiggs]
    rw [Finset.sum_eq_single i]
    · simp only [Dinv, Matrix.diagonal_apply_eq]
      rw [Finset.sum_eq_single j]
      · simp only [D, Matrix.diagonal_apply_eq, hΦ₂'_eq i j x]
        calc Real.exp (-(u i x)) * (Real.exp (u i x - u j x) * Φ₂ i j x) * Real.exp (u j x)
            = (Real.exp (-(u i x)) * Real.exp (u i x - u j x) * Real.exp (u j x)) * Φ₂ i j x := by
              ring
          _ = Φ₂ i j x := by
              rw [← Real.exp_add, ← Real.exp_add]
              have h0 : -(u i x) + (u i x - u j x) + u j x = 0 := by ring
              rw [h0, Real.exp_zero, one_mul]
      · intro l _ hlj; simp [D, Matrix.diagonal_apply_ne _ hlj]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    · intro k _ hki
      exact Finset.sum_eq_zero fun l _ => by simp [Dinv, Matrix.diagonal_apply_ne _ (Ne.symm hki)]
    · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- **Corollary — Full Nonlinear Central-Extended Solvable `ℝ_{>0} · U_N(ℝ)` Rigidity (3D):**
When BOTH `(A₁, Φ₁)` and `(A₂, Φ₂)` lie in the central-extended Lie algebra `ℝ · I_N ⊕ u_N(ℝ)`,
matching nonlinear scattering matrices force `φ₁ = φ₂`, `a₂ - a₁ = ∇u` (`u|_{S²_R} = 0`), and a
factorized solvable gauge `G(x) = exp(u(x)) • U(x) ∈ ℝ_{>0} · U_N(ℝ)` with unipotent `U` and
exact determinant `det(G(x)) = exp(N * u(x))`! -/
theorem curved_herglotz_nonlinear_central_solvable_rigidity_3D {N : ℕ} {n : ℝ → ℝ} {R : ℝ}
    {A₁ A₂ : Fin N → Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {DA₁ DA₂ : Fin N → Fin N → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    {Φ₁ Φ₂ : Fin N → Fin N → EuclideanSpace ℝ (Fin 3) → ℝ}
    {a₁ a₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hR : 0 < R) (hN : 0 < N) (hH : IsC2SimpleHerglotzRadial n R)
    (hA₁ : ∀ i j : Fin N, IsC1VectorFieldOnBall (A₁ i j) (DA₁ i j) R)
    (hA₂ : ∀ i j : Fin N, IsC1VectorFieldOnBall (A₂ i j) (DA₂ i j) R)
    (hΦ₁ : ∀ i j : Fin N, ContinuousOn (Φ₁ i j) (Metric.closedBall 0 R))
    (hΦ₂ : ∀ i j : Fin N, ContinuousOn (Φ₂ i j) (Metric.closedBall 0 R))
    (hu₁ : IsUpperTriangularField A₁ Φ₁ (Metric.closedBall 0 R))
    (hu₂ : IsUpperTriangularField A₂ Φ₂ (Metric.closedBall 0 R))
    (hdiag₁ : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, ∀ i : Fin N,
      A₁ i i x = a₁ x ∧ Φ₁ i i x = φ₁ x)
    (hdiag₂ : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, ∀ i : Fin N,
      A₂ i i x = a₂ x ∧ Φ₂ i i x = φ₂ x)
    (hscat : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen n c.γ c.γ' = radialBdryDist n R x y →
        borelParallelTransport n A₁ Φ₁ c 1 = borelParallelTransport n A₂ Φ₂ c 1) :
    (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, φ₁ x = φ₂ x) ∧
    ∃ (u : EuclideanSpace ℝ (Fin 3) → ℝ)
      (U : EuclideanSpace ℝ (Fin 3) → Matrix (Fin N) (Fin N) ℝ)
      (gradU : Fin N → Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (DgradU : Fin N → Fin N → EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)),
      ContinuousOn u (Metric.closedBall 0 R) ∧
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, u x = 0) ∧
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
        HasFDerivWithinAt u (innerSL ℝ (a₂ x - a₁ x)) (Metric.closedBall 0 R) x) ∧
      IsC1UnipotentGaugeOnBall U gradU DgradU R ∧
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
        (Real.exp (u x) • U x).det = Real.exp ((N : ℝ) * u x)) ∧
      (∀ i j : Fin N, ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
        gaugeTransformConn (fun z => Real.exp (u z) • U z)
          (fun z => Real.exp (-(u z)) • unipotentInv (U z))
          (fun p q z => Real.exp (u z) • (U z p q • (a₂ z - a₁ z) + gradU p q z))
          A₁ i j x = A₂ i j x) ∧
      (∀ i j : Fin N, ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
        gaugeTransformHiggs (fun z => Real.exp (u z) • U z)
          (fun z => Real.exp (-(u z)) • unipotentInv (U z)) Φ₁ i j x = Φ₂ i j x) := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  let i0 : Fin N := ⟨0, hN⟩
  have hdiag_rig := curved_herglotz_borel_diagonal_rigidity_3D hR hH hA₁ hA₂ hΦ₁ hΦ₂ hscat i0
  have hφ_eq : ∀ x ∈ Metric.closedBall (0 : E3) R, φ₁ x = φ₂ x := fun x hx => by
    rw [← (hdiag₁ x hx i0).2, ← (hdiag₂ x hx i0).2]; exact (hdiag_rig.1 x hx).symm
  obtain ⟨u, huc, hub, hud⟩ := hdiag_rig.2.1
  have hu_d : ∀ x ∈ Metric.closedBall (0 : E3) R,
      HasFDerivWithinAt u (innerSL ℝ (a₂ x - a₁ x)) (Metric.closedBall 0 R) x := by
    have h1 := hasFDerivWithinAt_closedBall_of_ball_b huc
      ((hA₂ i0 i0).cont_A.sub (hA₁ i0 i0).cont_A) hud
    intro x hx
    rw [← (hdiag₂ x hx i0).1, ← (hdiag₁ x hx i0).1]
    exact h1 x hx
  choose DsA₁ hDsA₁ using strictUpperConn_isC1 hA₁
  choose DsA₂ hDsA₂ using strictUpperConn_isC1 hA₂
  have hsΦ₁_c := strictUpperHiggs_cont hΦ₁
  have hsΦ₂_c := strictUpperHiggs_cont hΦ₂
  have hsu₁ : IsStrictlyUpperTriangularField (strictUpperConn A₁) (strictUpperHiggs Φ₁)
      (Metric.closedBall 0 R) := fun _ _ i j hij => by
    have hnot : ¬(i < j) := not_lt.2 hij
    simp [strictUpperConn, strictUpperHiggs, hnot]
  have hsu₂ : IsStrictlyUpperTriangularField (strictUpperConn A₂) (strictUpperHiggs Φ₂)
      (Metric.closedBall 0 R) := fun _ _ i j hij => by
    have hnot : ¬(i < j) := not_lt.2 hij
    simp [strictUpperConn, strictUpperHiggs, hnot]
  have huscat : ∀ x ∈ Metric.sphere (0 : E3) R, ∀ y ∈ Metric.sphere (0 : E3) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen n c.γ c.γ' = radialBdryDist n R x y →
        unipotentParallelTransport n (strictUpperConn A₁) (strictUpperHiggs Φ₁) c 1 =
          unipotentParallelTransport n (strictUpperConn A₂) (strictUpperHiggs Φ₂) c 1 := by
    intro x hx y hy c hmin
    have hγ_c : ContinuousOn c.γ (Icc 0 1) := fun t ht => (c.hasDeriv t ht).continuousWithinAt
    have hγ_maps : MapsTo c.γ (Icc 0 1) (Metric.closedBall 0 R) := fun t ht =>
      Metric.mem_closedBall.2 (by rw [dist_zero_right]; exact c.in_ball t ht)
    have hM₁_c := connHiggsMatrix_cont_of_ball hH.simple.cont hA₁ hΦ₁ c
    have hM₂_c := connHiggsMatrix_cont_of_ball hH.simple.cont hA₂ hΦ₂ c
    have hM₁_u : ∀ t ∈ Icc (0 : ℝ) 1, (connHiggsMatrix n A₁ Φ₁ c.γ c.γ' t).IsUpperTriangular :=
      fun t ht i j hij => by
        obtain ⟨hA0, hΦ0⟩ := hu₁ (c.γ t) (hγ_maps ht) i j hij
        simp [connHiggsMatrix, hA0, hΦ0]
    have hM₂_u : ∀ t ∈ Icc (0 : ℝ) 1, (connHiggsMatrix n A₂ Φ₂ c.γ c.γ' t).IsUpperTriangular :=
      fun t ht i j hij => by
        obtain ⟨hA0, hΦ0⟩ := hu₂ (c.γ t) (hγ_maps ht) i j hij
        simp [connHiggsMatrix, hA0, hΦ0]
    have hθ₁_c : ContinuousOn (fun t => inner ℝ (a₁ (c.γ t)) (c.γ' t) +
        φ₁ (c.γ t) * n ‖c.γ t‖ * ‖c.γ' t‖) (Icc 0 1) :=
      (hM₁_c i0 i0).congr fun t ht => by
        obtain ⟨hA0, hΦ0⟩ := hdiag₁ (c.γ t) (hγ_maps ht) i0
        simp [connHiggsMatrix, hA0, hΦ0]
    have hθ₂_c : ContinuousOn (fun t => inner ℝ (a₂ (c.γ t)) (c.γ' t) +
        φ₂ (c.γ t) * n ‖c.γ t‖ * ‖c.γ' t‖) (Icc 0 1) :=
      (hM₂_c i0 i0).congr fun t ht => by
        obtain ⟨hA0, hΦ0⟩ := hdiag₂ (c.γ t) (hγ_maps ht) i0
        simp [connHiggsMatrix, hA0, hΦ0]
    have hW := hscat x hx y hy c hmin
    have hθ_eq : (∫ s in (0 : ℝ)..1, inner ℝ (a₁ (c.γ s)) (c.γ' s) +
          φ₁ (c.γ s) * n ‖c.γ s‖ * ‖c.γ' s‖) =
        ∫ s in (0 : ℝ)..1, inner ℝ (a₂ (c.γ s)) (c.γ' s) +
          φ₂ (c.γ s) * n ‖c.γ s‖ * ‖c.γ' s‖ := by
      have h00 := congr_fun (congr_fun hW i0) i0
      rw [borelParallelTransport_diag n A₁ Φ₁ c ⟨zero_le_one, le_rfl⟩ i0,
          borelParallelTransport_diag n A₂ Φ₂ c ⟨zero_le_one, le_rfl⟩ i0] at h00
      have hph := neg_inj.1 (Real.exp_injective h00)
      have h1 : borelDiagPhase n A₁ Φ₁ c i0 1 =
          ∫ s in (0 : ℝ)..1, inner ℝ (a₁ (c.γ s)) (c.γ' s) +
            φ₁ (c.γ s) * n ‖c.γ s‖ * ‖c.γ' s‖ :=
        intervalIntegral.integral_congr fun s hs => by
          rw [uIcc_of_le zero_le_one] at hs
          obtain ⟨hA0, hΦ0⟩ := hdiag₁ (c.γ s) (hγ_maps hs) i0
          simp [connHiggsMatrix, hA0, hΦ0]
      have h2 : borelDiagPhase n A₂ Φ₂ c i0 1 =
          ∫ s in (0 : ℝ)..1, inner ℝ (a₂ (c.γ s)) (c.γ' s) +
            φ₂ (c.γ s) * n ‖c.γ s‖ * ‖c.γ' s‖ :=
        intervalIntegral.integral_congr fun s hs => by
          rw [uIcc_of_le zero_le_one] at hs
          obtain ⟨hA0, hΦ0⟩ := hdiag₂ (c.γ s) (hγ_maps hs) i0
          simp [connHiggsMatrix, hA0, hΦ0]
      rwa [h1, h2] at hph
    rw [borelParallelTransport_eq_central_smul_unipotent hM₁_c hM₁_u
          (fun t ht => hdiag₁ (c.γ t) (hγ_maps ht)) hθ₁_c ⟨zero_le_one, le_rfl⟩,
        borelParallelTransport_eq_central_smul_unipotent hM₂_c hM₂_u
          (fun t ht => hdiag₂ (c.γ t) (hγ_maps ht)) hθ₂_c ⟨zero_le_one, le_rfl⟩,
        hθ_eq] at hW
    exact smul_right_injective _ (Real.exp_pos _).ne' hW
  obtain ⟨U, gradU, DgradU, hU_gauge, hU_A, hU_Φ⟩ :=
    curved_herglotz_nonlinear_unipotent_nonAbelian_rigidity_3D hR hH hDsA₁ hDsA₂
      hsΦ₁_c hsΦ₂_c hsu₁ hsu₂ huscat
  refine ⟨hφ_eq, u, U, gradU, DgradU, huc, hub, hu_d, hU_gauge, ?_, ?_, ?_⟩
  · intro x hx
    have hbp : IsBorelPosMatrix (Real.exp (u x) • U x) :=
      ⟨fun i j hij => by simp [(hU_gauge.unipotent x hx).2 i j hij],
       fun i => by simp [(hU_gauge.unipotent x hx).1 i, Real.exp_pos]⟩
    rw [borel_det_eq_prod hbp]
    have hprod : (∏ i : Fin N, (Real.exp (u x) • U x) i i) = ∏ _ : Fin N, Real.exp (u x) :=
      Finset.prod_congr rfl fun i _ => by simp [(hU_gauge.unipotent x hx).1 i]
    rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
  · intro i j x hx
    have hUinvU : unipotentInv (U x) * U x = 1 := unipotentInv_mul (hU_gauge.unipotent x hx)
    have hA1U : gaugeTransformConn U (fun z => unipotentInv (U z)) gradU A₁ i j x =
        (if i = j then a₁ x else 0) + strictUpperConn A₂ i j x := by
      obtain ⟨hsplit, -⟩ := gaugeTransform_add_central (U := U)
        (Uinv := fun z => unipotentInv (U z)) (gradU := gradU) (A := A₁) (Φ := Φ₁) hUinvU
        (fun a b hab => (hu₁ x hx a b hab).1) (fun a b hab => (hu₁ x hx a b hab).2) (hdiag₁ x hx)
      rw [hsplit i j, hU_A i j x hx]
    dsimp only [gaugeTransformConn] at hA1U ⊢
    have hsm : ∀ k : Fin N, (Real.exp (-(u x)) • unipotentInv (U x)) i k •
        (Real.exp (u x) • (U x k j • (a₂ x - a₁ x) + gradU k j x) +
          ∑ l : Fin N, (Real.exp (u x) • U x) l j • A₁ k l x) =
        (unipotentInv (U x) i k * U x k j) • (a₂ x - a₁ x) +
          unipotentInv (U x) i k • (gradU k j x + ∑ l : Fin N, U x l j • A₁ k l x) := by
      intro k
      have he : Real.exp (-(u x)) * Real.exp (u x) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have hsum : ∑ l : Fin N, (Real.exp (u x) • U x) l j • A₁ k l x =
          Real.exp (u x) • ∑ l : Fin N, U x l j • A₁ k l x := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun l _ => by simp [smul_smul]
      rw [hsum, ← smul_add, Matrix.smul_apply, smul_eq_mul, smul_smul]
      have hmul : Real.exp (-(u x)) * unipotentInv (U x) i k * Real.exp (u x) =
          unipotentInv (U x) i k := by
        calc Real.exp (-(u x)) * unipotentInv (U x) i k * Real.exp (u x)
            = (Real.exp (-(u x)) * Real.exp (u x)) * unipotentInv (U x) i k := by ring
          _ = unipotentInv (U x) i k := by rw [he, one_mul]
      rw [hmul, add_assoc, smul_add, smul_smul]
    simp_rw [hsm, Finset.sum_add_distrib, ← Finset.sum_smul]
    have hmul : (unipotentInv (U x) * U x) i j = (1 : Matrix (Fin N) (Fin N) ℝ) i j := by
      rw [hUinvU]
    rw [show (∑ k : Fin N, unipotentInv (U x) i k * U x k j) = (unipotentInv (U x) * U x) i j from
        rfl, hmul, hA1U]
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · simp [Matrix.one_apply_ne (ne_of_lt hlt), ne_of_lt hlt, strictUpperConn, hlt]
    · simp [Matrix.one_apply_eq, strictUpperConn, (hdiag₂ x hx i).1]
    · simp [Matrix.one_apply_ne (ne_of_gt hgt), ne_of_gt hgt, strictUpperConn,
        not_lt.2 hgt.le, (hu₂ x hx i j hgt).1]
  · intro i j x hx
    have hUinvU : unipotentInv (U x) * U x = 1 := unipotentInv_mul (hU_gauge.unipotent x hx)
    have hΦ1U : gaugeTransformHiggs U (fun z => unipotentInv (U z)) Φ₁ i j x =
        (if i = j then φ₁ x else 0) + strictUpperHiggs Φ₂ i j x := by
      obtain ⟨-, hsplit⟩ := gaugeTransform_add_central (U := U)
        (Uinv := fun z => unipotentInv (U z)) (gradU := gradU) (A := A₁) (Φ := Φ₁) hUinvU
        (fun a b hab => (hu₁ x hx a b hab).1) (fun a b hab => (hu₁ x hx a b hab).2) (hdiag₁ x hx)
      rw [hsplit i j, hU_Φ i j x hx]
    dsimp only [gaugeTransformHiggs] at hΦ1U ⊢
    have hterm : ∀ k l : Fin N,
        (Real.exp (-(u x)) • unipotentInv (U x)) i k * Φ₁ k l x * (Real.exp (u x) • U x) l j =
          unipotentInv (U x) i k * Φ₁ k l x * U x l j := by
      intro k l
      have he : Real.exp (-(u x)) * Real.exp (u x) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      simp only [Matrix.smul_apply, smul_eq_mul]
      calc Real.exp (-(u x)) * unipotentInv (U x) i k * Φ₁ k l x * (Real.exp (u x) * U x l j)
          = (Real.exp (-(u x)) * Real.exp (u x)) *
              (unipotentInv (U x) i k * Φ₁ k l x * U x l j) := by ring
        _ = unipotentInv (U x) i k * Φ₁ k l x * U x l j := by rw [he, one_mul]
    simp_rw [hterm]
    rw [hΦ1U]
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · simp [ne_of_lt hlt, strictUpperHiggs, hlt]
    · simp [strictUpperHiggs, hφ_eq x hx, (hdiag₂ x hx i).2]
    · simp [ne_of_gt hgt, strictUpperHiggs, not_lt.2 hgt.le, (hu₂ x hx i j hgt).2]

/-! ## Section 5: Outer-Shell Nonlinear `B_N^+(ℝ)` Rigidity, Cloaking & `quadIndex 1 10` Witness -/

omit [CompleteSpace V] in
/-- **Exact interior-cloaking sharpness converse for positive Borel `B_N^+(ℝ)` transport:**
any two upper-triangular pairs `(A₁, Φ₁)` and `(A₂, Φ₂)` agreeing on the outer shell
`Metric.closedBall 0 R \ Metric.ball 0 r₀` (completely arbitrary inside `Metric.ball 0 r₀`!)
produce identically equal `borelParallelTransport` matrices along every `r₀`-avoiding curve. -/
theorem outerShell_borel_cloaking_converse {N : ℕ} {n : ℝ → ℝ} {R r₀ : ℝ} {x y : V}
    {A₁ A₂ : Fin N → Fin N → V → V} {Φ₁ Φ₂ : Fin N → Fin N → V → ℝ}
    (hA_eq : ∀ z ∈ Metric.closedBall (0 : V) R \ Metric.ball 0 r₀,
      ∀ i j : Fin N, A₁ i j z = A₂ i j z)
    (hΦ_eq : ∀ z ∈ Metric.closedBall (0 : V) R \ Metric.ball 0 r₀,
      ∀ i j : Fin N, Φ₁ i j z = Φ₂ i j z)
    (c : AdmissibleRadialCurve R x y) (hAvoid : ∀ t ∈ Icc (0 : ℝ) 1, r₀ < ‖c.γ t‖) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      borelParallelTransport n A₁ Φ₁ c t = borelParallelTransport n A₂ Φ₂ c t := by
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, c.γ s ∈ Metric.closedBall (0 : V) R \ Metric.ball 0 r₀ :=
    fun s hs => ⟨Metric.mem_closedBall.2 (by rw [dist_zero_right]; exact c.in_ball s hs),
      by rw [Metric.mem_ball, dist_zero_right, not_lt]; exact (hAvoid s hs).le⟩
  have hM_eq : ∀ s ∈ Icc (0 : ℝ) 1,
      connHiggsMatrix n A₁ Φ₁ c.γ c.γ' s = connHiggsMatrix n A₂ Φ₂ c.γ c.γ' s := fun s hs => by
    ext a b
    simp [connHiggsMatrix, hA_eq (c.γ s) (hmem s hs) a b, hΦ_eq (c.γ s) (hmem s hs) a b]
  have hph_eq : ∀ i : Fin N, ∀ t ∈ Icc (0 : ℝ) 1,
      borelDiagPhase n A₁ Φ₁ c i t = borelDiagPhase n A₂ Φ₂ c i t := fun i t ht => by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht.1] at hs
    rw [hM_eq s ⟨hs.1, hs.2.trans ht.2⟩]
  have hconj_eq : ∀ s ∈ Icc (0 : ℝ) 1,
      borelConjStrictMat n A₁ Φ₁ c s = borelConjStrictMat n A₂ Φ₂ c s := fun s hs => by
    ext i j
    simp only [borelConjStrictMat, Matrix.of_apply]
    split_ifs with hij
    · rw [hph_eq i s hs, hph_eq j s hs, hM_eq s hs]
    · rfl
  have hpic : ∀ k : ℕ, ∀ t ∈ Icc (0 : ℝ) 1,
      borelUnipotentPicard n A₁ Φ₁ c k t = borelUnipotentPicard n A₂ Φ₂ c k t := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro t ht; ext i j
      simp only [borelUnipotentPicard, Matrix.of_apply]; congr 1
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le ht.1] at hs
      have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
      rw [hconj_eq s hsI, ih s hsI]
  intro t ht
  dsimp only [borelParallelTransport]
  have hΛ : borelDiagExp n A₁ Φ₁ c t = borelDiagExp n A₂ Φ₂ c t := by
    ext i j; simp [borelDiagExp, Matrix.diagonal_apply, hph_eq i t ht]
  rw [hΛ, hpic N t ht]

/-- Smooth `C^∞` outer-shell radial cutoff `χ(x) = 1 - b(x)` built from `ContDiffBump` with strict
interior radii `a < rIn < rOut < b_rad`: vanishes identically with `gradχ = 0` and `Dgradχ = 0` on
`{‖x‖ ≤ a}`, and equals `1` with `gradχ = 0` and `Dgradχ = 0` on `{b_rad ≤ ‖x‖}`! -/
private lemma smooth_outerShell_cutoff {a b_rad R : ℝ} (ha0 : 0 < a) (hab : a < b_rad) :
    ∃ (χ : V → ℝ) (gradχ : V → V) (Dgradχ : V → V →L[ℝ] V),
      ContinuousOn χ (Metric.closedBall 0 R) ∧
      (∀ x : V, HasFDerivAt χ (innerSL ℝ (gradχ x)) x) ∧
      IsC1VectorFieldOnBall gradχ Dgradχ R ∧
      (∀ x : V, ‖x‖ ≤ a → χ x = 0 ∧ gradχ x = 0 ∧ Dgradχ x = 0) ∧
      (∀ x : V, b_rad ≤ ‖x‖ → χ x = 1 ∧ gradχ x = 0 ∧ Dgradχ x = 0) := by
  let rIn : ℝ := a + (b_rad - a) / 4
  let rOut : ℝ := b_rad - (b_rad - a) / 4
  have hrIn_pos : 0 < rIn := by dsimp only [rIn]; linarith
  have hrIn_lt : rIn < rOut := by dsimp only [rIn, rOut]; linarith
  have ha_lt_rIn : a < rIn := by dsimp only [rIn]; linarith
  have hrOut_lt_b : rOut < b_rad := by dsimp only [rOut]; linarith
  let b : ContDiffBump (0 : V) := ⟨rIn, rOut, hrIn_pos, hrIn_lt⟩
  let χ : V → ℝ := fun x => 1 - b x
  let gradχ : V → V := fun x => (InnerProductSpace.toDual ℝ V).symm (fderiv ℝ χ x)
  let Dgradχ : V → V →L[ℝ] V := fun x => fderiv ℝ gradχ x
  have hχ_cd : ContDiff ℝ 2 χ := contDiff_const.sub b.contDiff
  have hgradχ_cd : ContDiff ℝ 1 gradχ :=
    (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.contDiff.comp
      (hχ_cd.fderiv_right (by norm_num))
  have hχ_d : ∀ x : V, HasFDerivAt χ (innerSL ℝ (gradχ x)) x := by
    intro x
    have h1 : HasFDerivAt χ (fderiv ℝ χ x) x := (hχ_cd.differentiable (by norm_num) x).hasFDerivAt
    convert h1 using 1
    ext w
    simp [gradχ, innerSL_apply_apply]
  have hgradχ_c1 : IsC1VectorFieldOnBall gradχ Dgradχ R :=
    ⟨fun x _ => ((hgradχ_cd.differentiable (by norm_num) x).hasFDerivAt).hasFDerivWithinAt,
     hgradχ_cd.continuous.continuousOn,
     (hgradχ_cd.continuous_fderiv (by norm_num)).continuousOn⟩
  have hlo_ball : ∀ z : V, ‖z‖ < rIn → χ z = 0 ∧ gradχ z = 0 := fun z hz => by
    have hev : χ =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      filter_upwards [b.eventuallyEq_one_of_mem_ball
        (by simpa [Metric.mem_ball, dist_zero_right] using hz)] with q hq
      simp [χ, hq]
    refine ⟨by simpa using hev.eq_of_nhds, ?_⟩
    have hf0 : fderiv ℝ χ z = 0 := by rw [hev.fderiv_eq]; exact fderiv_const_apply (0 : ℝ)
    simp [gradχ, hf0]
  have hhi_open : ∀ z : V, rOut < ‖z‖ → χ z = 1 ∧ gradχ z = 0 := fun z hz => by
    have hopen : IsOpen {q : V | rOut < ‖q‖} := isOpen_lt continuous_const continuous_norm
    have hev : χ =ᶠ[𝓝 z] fun _ => (1 : ℝ) := by
      filter_upwards [hopen.mem_nhds hz] with q hq
      have h0 : b q = 0 := b.zero_of_le_dist (by simpa [dist_zero_right] using le_of_lt hq)
      simp [χ, h0]
    refine ⟨by simpa using hev.eq_of_nhds, ?_⟩
    have hf0 : fderiv ℝ χ z = 0 := by rw [hev.fderiv_eq]; exact fderiv_const_apply (1 : ℝ)
    simp [gradχ, hf0]
  refine ⟨χ, gradχ, Dgradχ, hχ_cd.continuous.continuousOn, hχ_d, hgradχ_c1, ?_, ?_⟩
  · intro x hxa
    have hxr : ‖x‖ < rIn := lt_of_le_of_lt hxa ha_lt_rIn
    obtain ⟨hχ0, hg0⟩ := hlo_ball x hxr
    have hev : gradχ =ᶠ[𝓝 x] fun _ => (0 : V) := by
      filter_upwards [(Metric.isOpen_ball (x := (0 : V)) (ε := rIn)).mem_nhds
        (by simpa [Metric.mem_ball, dist_zero_right] using hxr)] with z hz
      exact (hlo_ball z (by simpa [Metric.mem_ball, dist_zero_right] using hz)).2
    have hD0 : Dgradχ x = 0 := by
      dsimp only [Dgradχ]; rw [hev.fderiv_eq]; exact fderiv_const_apply (0 : V)
    exact ⟨hχ0, hg0, hD0⟩
  · intro x hxb
    have hxr : rOut < ‖x‖ := lt_of_lt_of_le hrOut_lt_b hxb
    obtain ⟨hχ1, hg0⟩ := hhi_open x hxr
    have hopen : IsOpen {q : V | rOut < ‖q‖} := isOpen_lt continuous_const continuous_norm
    have hev : gradχ =ᶠ[𝓝 x] fun _ => (0 : V) := by
      filter_upwards [hopen.mem_nhds hxr] with z hz
      exact (hhi_open z hz).2
    have hD0 : Dgradχ x = 0 := by
      dsimp only [Dgradχ]; rw [hev.fderiv_eq]; exact fderiv_const_apply (0 : V)
    exact ⟨hχ1, hg0, hD0⟩

/-- Smooth global `C¹`-gradient extension of an outer-shell potential `u` (`∇u = g` on
`ball 0 R \ closedBall 0 r₀`, `u|_{S²_R} = 0`) to the full closed ball `Metric.closedBall 0 R`,
agreeing identically with `(u, g)` on `{r_mid ≤ ‖x‖}`! -/
private lemma outerShell_potential_smooth_extension {R r₀ r_mid : ℝ}
    {u : V → ℝ} {g : V → V} {Dg : V → V →L[ℝ] V}
    (hr₀0 : 0 < r₀) (hr₀m : r₀ < r_mid) (hmR : r_mid < R)
    (hu_c : ContinuousOn u (Metric.closedBall 0 R \ Metric.ball 0 r₀))
    (hu_b : ∀ x ∈ Metric.sphere (0 : V) R, u x = 0)
    (hu_d : ∀ x ∈ Metric.ball (0 : V) R \ Metric.closedBall 0 r₀,
      HasFDerivAt u (innerSL ℝ (g x)) x)
    (hg : IsC1VectorFieldOnBall g Dg R) :
    ∃ (uExt : V → ℝ) (guExt : V → V) (DguExt : V → V →L[ℝ] V),
      ContinuousOn uExt (Metric.closedBall 0 R) ∧
      (∀ x ∈ Metric.sphere (0 : V) R, uExt x = 0) ∧
      (∀ x ∈ Metric.closedBall (0 : V) R,
        HasFDerivWithinAt uExt (innerSL ℝ (guExt x)) (Metric.closedBall 0 R) x) ∧
      IsC1VectorFieldOnBall guExt DguExt R ∧
      (∀ x : V, r_mid ≤ ‖x‖ → uExt x = u x ∧ guExt x = g x) := by
  let r_cut : ℝ := (r₀ + r_mid) / 2
  let a₀ : ℝ := (r₀ + r_cut) / 2
  have hr₀_a : r₀ < a₀ := by dsimp only [a₀, r_cut]; linarith
  have ha_cut : a₀ < r_cut := by dsimp only [a₀, r_cut]; linarith
  have hcut_mid : r_cut < r_mid := by dsimp only [r_cut]; linarith
  have ha₀_pos : 0 < a₀ := hr₀0.trans hr₀_a
  obtain ⟨χ, gradχ, Dgradχ, hχ_c, hχ_d, hgradχ_c1, hcut_lo, hcut_hi⟩ :=
    smooth_outerShell_cutoff (V := V) (R := R) ha₀_pos ha_cut
  let uExt : V → ℝ := fun x => if ‖x‖ ≤ a₀ then 0 else χ x * u x
  let guExt : V → V := fun x => if ‖x‖ ≤ a₀ then 0 else χ x • g x + u x • gradχ x
  let DguExt : V → V →L[ℝ] V := fun x =>
    if ‖x‖ ≤ a₀ then 0 else
      (χ x • Dg x + (innerSL ℝ (gradχ x)).smulRight (g x)) +
      (u x • Dgradχ x + (innerSL ℝ (g x)).smulRight (gradχ x))
  have hD_lo : ∀ z : V, ‖z‖ ≤ a₀ →
      (χ z • Dg z + (innerSL ℝ (gradχ z)).smulRight (g z)) +
      (u z • Dgradχ z + (innerSL ℝ (g z)).smulRight (gradχ z)) = 0 := fun z hza => by
    obtain ⟨hχ0, hg0, hD0⟩ := hcut_lo z hza
    rw [hχ0, hg0, hD0, map_zero, zero_smul ℝ, ContinuousLinearMap.zero_smulRight, zero_add,
      smul_zero, ContinuousLinearMap.smulRight_zero, add_zero, add_zero]
  have hu_ext_shell : ∀ x : V, r_mid ≤ ‖x‖ → uExt x = u x ∧ guExt x = g x := fun x hxm => by
    have hna : ¬(‖x‖ ≤ a₀) := by linarith
    obtain ⟨hχ1, hg0, -⟩ := hcut_hi x (by linarith)
    simp [uExt, guExt, hna, hχ1, hg0]
  have hu_at_of_ge : ∀ x ∈ Metric.closedBall (0 : V) R, a₀ ≤ ‖x‖ →
      ContinuousWithinAt u (Metric.closedBall 0 R) x := fun x hx hxa => by
    have hmem : x ∈ Metric.closedBall (0 : V) R \ Metric.ball 0 r₀ :=
      ⟨hx, by rw [Metric.mem_ball, dist_zero_right, not_lt]; linarith⟩
    have hopen : (Metric.closedBall (0 : V) r₀)ᶜ ∈ 𝓝 x :=
      Metric.isClosed_closedBall.isOpen_compl.mem_nhds
        (by rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]; linarith)
    refine (hu_c x hmem).mono_of_mem_nhdsWithin ?_
    filter_upwards [nhdsWithin_le_nhds hopen, self_mem_nhdsWithin] with z hz1 hz2
    exact ⟨hz2, fun hb => hz1 (Metric.ball_subset_closedBall hb)⟩
  have huExt_c : ContinuousOn uExt (Metric.closedBall 0 R) := by
    intro x hx
    by_cases hxa : ‖x‖ < a₀
    · refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_
        (by simp [uExt, hxa.le])
      filter_upwards [nhdsWithin_le_nhds ((Metric.isOpen_ball (x := (0 : V)) (ε := a₀)).mem_nhds
        (by simpa [Metric.mem_ball, dist_zero_right] using hxa))] with z hz
      simp [uExt, (by simpa [Metric.mem_ball, dist_zero_right] using hz : ‖z‖ < a₀).le]
    · push Not at hxa
      refine ((hχ_c x hx).mul (hu_at_of_ge x hx hxa)).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with z _
        by_cases hza : ‖z‖ ≤ a₀
        · simp [uExt, hza, (hcut_lo z hza).1]
        · simp [uExt, hza]
      · by_cases hxe : ‖x‖ ≤ a₀
        · simp [uExt, hxe, (hcut_lo x hxe).1]
        · simp [uExt, hxe]
  have hsm1_c : ContinuousOn (fun x => (innerSL ℝ (gradχ x)).smulRight (g x))
      (Metric.closedBall 0 R) :=
    ((ContinuousLinearMap.smulRightL ℝ V V).continuous.comp_continuousOn
      ((innerSL ℝ (E := V)).continuous.comp_continuousOn hgradχ_c1.cont_A)).clm_apply hg.cont_A
  have hsm2_c : ContinuousOn (fun x => (innerSL ℝ (g x)).smulRight (gradχ x))
      (Metric.closedBall 0 R) :=
    ((ContinuousLinearMap.smulRightL ℝ V V).continuous.comp_continuousOn
      ((innerSL ℝ (E := V)).continuous.comp_continuousOn hg.cont_A)).clm_apply hgradχ_c1.cont_A
  have hgu_c : ContinuousOn guExt (Metric.closedBall 0 R) := by
    intro x hx
    by_cases hxa : ‖x‖ < a₀
    · refine (continuousWithinAt_const (b := (0 : V))).congr_of_eventuallyEq ?_
        (by simp [guExt, hxa.le])
      filter_upwards [nhdsWithin_le_nhds ((Metric.isOpen_ball (x := (0 : V)) (ε := a₀)).mem_nhds
        (by simpa [Metric.mem_ball, dist_zero_right] using hxa))] with z hz
      simp [guExt, (by simpa [Metric.mem_ball, dist_zero_right] using hz : ‖z‖ < a₀).le]
    · push Not at hxa
      have hsum_at := ((hχ_c x hx).smul (hg.cont_A x hx)).add
        ((hu_at_of_ge x hx hxa).smul (hgradχ_c1.cont_A x hx))
      refine hsum_at.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with z _
        by_cases hza : ‖z‖ ≤ a₀
        · obtain ⟨hχ0, hg0, -⟩ := hcut_lo z hza
          simp [guExt, hza, hχ0, hg0]
        · simp [guExt, hza]
      · by_cases hxe : ‖x‖ ≤ a₀
        · obtain ⟨hχ0, hg0, -⟩ := hcut_lo x hxe
          simp [guExt, hxe, hχ0, hg0]
        · simp [guExt, hxe]
  have hDgu_c : ContinuousOn DguExt (Metric.closedBall 0 R) := by
    intro x hx
    by_cases hxa : ‖x‖ < a₀
    · refine (continuousWithinAt_const (b := (0 : V →L[ℝ] V))).congr_of_eventuallyEq ?_
        (by simp [DguExt, hxa.le])
      filter_upwards [nhdsWithin_le_nhds ((Metric.isOpen_ball (x := (0 : V)) (ε := a₀)).mem_nhds
        (by simpa [Metric.mem_ball, dist_zero_right] using hxa))] with z hz
      simp [DguExt, (by simpa [Metric.mem_ball, dist_zero_right] using hz : ‖z‖ < a₀).le]
    · push Not at hxa
      have ht1 := ((hχ_c x hx).smul (hg.cont_DA x hx)).add (hsm1_c x hx)
      have ht2 := ((hu_at_of_ge x hx hxa).smul (hgradχ_c1.cont_DA x hx)).add (hsm2_c x hx)
      refine (ht1.add ht2).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with z _
        change DguExt z = (χ z • Dg z + (innerSL ℝ (gradχ z)).smulRight (g z)) +
          (u z • Dgradχ z + (innerSL ℝ (g z)).smulRight (gradχ z))
        by_cases hza : ‖z‖ ≤ a₀
        · rw [show DguExt z = 0 by simp only [DguExt, hza, ↓reduceIte], hD_lo z hza]
        · simp only [DguExt, hza, ↓reduceIte]
      · change DguExt x = (χ x • Dg x + (innerSL ℝ (gradχ x)).smulRight (g x)) +
          (u x • Dgradχ x + (innerSL ℝ (g x)).smulRight (gradχ x))
        by_cases hxe : ‖x‖ ≤ a₀
        · rw [show DguExt x = 0 by simp only [DguExt, hxe, ↓reduceIte], hD_lo x hxe]
        · simp only [DguExt, hxe, ↓reduceIte]
  have hgu_d : ∀ x ∈ Metric.closedBall (0 : V) R,
      HasFDerivWithinAt guExt (DguExt x) (Metric.closedBall 0 R) x := by
    intro x hx
    by_cases hxb : ‖x‖ < R
    · have hxb_m : x ∈ Metric.ball (0 : V) R := by
        simpa [Metric.mem_ball, dist_zero_right] using hxb
      refine HasFDerivAt.hasFDerivWithinAt ?_
      by_cases hxa : ‖x‖ < a₀
      · rw [show DguExt x = 0 by simp only [DguExt, hxa.le, ↓reduceIte]]
        refine (hasFDerivAt_const (0 : V) x).congr_of_eventuallyEq ?_
        filter_upwards [(Metric.isOpen_ball (x := (0 : V)) (ε := a₀)).mem_nhds
          (by simpa [Metric.mem_ball, dist_zero_right] using hxa)] with z hz
        simp [guExt, (by simpa [Metric.mem_ball, dist_zero_right] using hz : ‖z‖ < a₀).le]
      · push Not at hxa
        have hmem_open : x ∈ Metric.ball (0 : V) R \ Metric.closedBall 0 r₀ :=
          ⟨hxb_m, by rw [Metric.mem_closedBall, dist_zero_right, not_le]; linarith⟩
        have hxB : Metric.closedBall (0 : V) R ∈ 𝓝 x :=
          Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hxb_m) Metric.ball_subset_closedBall
        have hg_d : HasFDerivAt g (Dg x) x := (hg.hasFDeriv x hx).hasFDerivAt hxB
        have hgx_d : HasFDerivAt gradχ (Dgradχ x) x := (hgradχ_c1.hasFDeriv x hx).hasFDerivAt hxB
        have hsum := ((hχ_d x).fun_smul hg_d).add ((hu_d x hmem_open).fun_smul hgx_d)
        have hD_at : DguExt x =
            (χ x • Dg x + (innerSL ℝ (gradχ x)).smulRight (g x)) +
            (u x • Dgradχ x + (innerSL ℝ (g x)).smulRight (gradχ x)) := by
          by_cases hxe : ‖x‖ ≤ a₀
          · rw [show DguExt x = 0 by simp only [DguExt, hxe, ↓reduceIte], hD_lo x hxe]
          · simp only [DguExt, hxe, ↓reduceIte]
        rw [hD_at]
        refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
        by_cases hza : ‖z‖ ≤ a₀
        · obtain ⟨hχ0, hg0, -⟩ := hcut_lo z hza
          simp [guExt, hza, hχ0, hg0]
        · simp [guExt, hza]
    · have hxr : r_cut < ‖x‖ := by linarith
      have hopen : IsOpen {z : V | r_cut < ‖z‖} := isOpen_lt continuous_const continuous_norm
      have hDg_eq : DguExt x = Dg x := by
        have hna : ¬(‖x‖ ≤ a₀) := by linarith
        obtain ⟨hχ1, hg0, hD0⟩ := hcut_hi x hxr.le
        simp only [DguExt, hna, ↓reduceIte]
        rw [hχ1, hg0, hD0, map_zero, one_smul, ContinuousLinearMap.zero_smulRight, add_zero,
          smul_zero, ContinuousLinearMap.smulRight_zero, add_zero, add_zero]
      rw [hDg_eq]
      refine (hg.hasFDeriv x hx).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hxr)] with z hz
        have hna : ¬(‖z‖ ≤ a₀) := by linarith
        obtain ⟨hχ1, hg0, -⟩ := hcut_hi z hz.le
        simp [guExt, hna, hχ1, hg0]
      · have hna : ¬(‖x‖ ≤ a₀) := by linarith
        obtain ⟨hχ1, hg0, -⟩ := hcut_hi x hxr.le
        simp [guExt, hna, hχ1, hg0]
  have huExt_d : ∀ x ∈ Metric.closedBall (0 : V) R,
      HasFDerivWithinAt uExt (innerSL ℝ (guExt x)) (Metric.closedBall 0 R) x := by
    refine hasFDerivWithinAt_closedBall_of_ball_b huExt_c hgu_c fun x hx => ?_
    by_cases hxa : ‖x‖ < a₀
    · rw [show guExt x = 0 by simp only [guExt, hxa.le, ↓reduceIte], map_zero]
      refine (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq ?_
      filter_upwards [(Metric.isOpen_ball (x := (0 : V)) (ε := a₀)).mem_nhds
        (by simpa [Metric.mem_ball, dist_zero_right] using hxa)] with z hz
      simp [uExt, (by simpa [Metric.mem_ball, dist_zero_right] using hz : ‖z‖ < a₀).le]
    · push Not at hxa
      have hmem_open : x ∈ Metric.ball (0 : V) R \ Metric.closedBall 0 r₀ :=
        ⟨hx, by rw [Metric.mem_closedBall, dist_zero_right, not_le]; linarith⟩
      have hmul := (hχ_d x).fun_mul (hu_d x hmem_open)
      have hgx_eq : χ x • innerSL ℝ (g x) + u x • innerSL ℝ (gradχ x) = innerSL ℝ (guExt x) := by
        by_cases hxe : ‖x‖ ≤ a₀
        · obtain ⟨hχ0, hg0, -⟩ := hcut_lo x hxe
          simp only [guExt, hxe, ↓reduceIte, hχ0, hg0, map_zero, zero_smul ℝ, smul_zero, add_zero]
        · simp only [guExt, hxe, ↓reduceIte, map_add, map_smul]
      rw [← hgx_eq]
      refine hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
      by_cases hza : ‖z‖ ≤ a₀
      · simp [uExt, hza, (hcut_lo z hza).1]
      · simp [uExt, hza]
  refine ⟨uExt, guExt, DguExt, huExt_c, fun x hx => ?_, huExt_d, ⟨hgu_d, hgu_c, hDgu_c⟩,
    hu_ext_shell⟩
  have hxn : ‖x‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hx
  rw [(hu_ext_shell x (by linarith)).1, hu_b x hx]

/-- **CROWN JEWEL 2 — Outer-Shell 3D Arbitrary-Amplitude Full Nonlinear Positive Borel `B_N^+(ℝ)`
Connection & Higgs Scattering Rigidity:**
For ANY `0 < r₀ < r₁ < R`, ANY matrix dimension `N : ℕ`, ANY `C²` simple Herglotz radial index `n`
on `[0, R]`, ANY upper-triangular `(A₁, Φ₁)` with equal diagonals `(a₁, φ₁)` on the outer shell,
and **ANY COMPLETELY ARBITRARY upper-triangular Borel `(A₂, Φ₂)`** (unrestricted inside
`Metric.ball 0 r₀`, possibly all distinct diagonals!): matching nonlinear Borel scattering matrices
along minimizing `C¹` curves avoiding `Metric.closedBall 0 r₀` yields a **global `C¹` positive
Borel gauge `G : E3 → B_N^+(ℝ)` on `Metric.closedBall 0 R`** with `G|_{S²_R} = 1` achieving exact
nonlinear gauge equivalence `A₂ = G⁻¹ dG + G⁻¹ A₁ G` and `Φ₂ = G⁻¹ Φ₁ G` everywhere on
`Metric.closedBall 0 R \ Metric.ball 0 r₁`! -/
theorem curved_herglotz_outerShell_nonlinear_borel_rigidity_3D {N : ℕ} {n : ℝ → ℝ} {R r₀ : ℝ}
    {A₁ A₂ : Fin N → Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {DA₁ DA₂ : Fin N → Fin N → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    {Φ₁ Φ₂ : Fin N → Fin N → EuclideanSpace ℝ (Fin 3) → ℝ}
    {a₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {φ₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hR : 0 < R) (hr₀0 : 0 < r₀) (hH : IsC2SimpleHerglotzRadial n R)
    (hA₁ : ∀ i j : Fin N, IsC1VectorFieldOnBall (A₁ i j) (DA₁ i j) R)
    (hA₂ : ∀ i j : Fin N, IsC1VectorFieldOnBall (A₂ i j) (DA₂ i j) R)
    (hΦ₁ : ∀ i j : Fin N, ContinuousOn (Φ₁ i j) (Metric.closedBall 0 R \ Metric.ball 0 r₀))
    (hΦ₂ : ∀ i j : Fin N, ContinuousOn (Φ₂ i j) (Metric.closedBall 0 R \ Metric.ball 0 r₀))
    (hu₁ : IsUpperTriangularField A₁ Φ₁ (Metric.closedBall 0 R \ Metric.ball 0 r₀))
    (hu₂ : IsUpperTriangularField A₂ Φ₂ (Metric.closedBall 0 R \ Metric.ball 0 r₀))
    (hdiag₁ : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.ball 0 r₀,
      ∀ i : Fin N, A₁ i i x = a₁ x ∧ Φ₁ i i x = φ₁ x)
    (hscat : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen n c.γ c.γ' = radialBdryDist n R x y →
        (∀ t ∈ Icc (0 : ℝ) 1, r₀ < ‖c.γ t‖) →
        borelParallelTransport n A₁ Φ₁ c 1 = borelParallelTransport n A₂ Φ₂ c 1) :
    ∀ r₁ : ℝ, r₀ < r₁ → r₁ < R →
      ∃ (G : EuclideanSpace ℝ (Fin 3) → Matrix (Fin N) (Fin N) ℝ)
        (gradG : Fin N → Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
        (DgradG : Fin N → Fin N → EuclideanSpace ℝ (Fin 3) →
          EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)),
        IsC1BorelGaugeOnBall G gradG DgradG R ∧
        (∀ i j : Fin N,
          ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.ball 0 r₁,
            gaugeTransformConn G (fun z => borelInv (G z)) gradG A₁ i j x = A₂ i j x) ∧
        (∀ i j : Fin N,
          ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.ball 0 r₁,
            gaugeTransformHiggs G (fun z => borelInv (G z)) Φ₁ i j x = Φ₂ i j x) := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  intro r₁ hr₀₁ hr₁R
  have hr₀R : r₀ < R := hr₀₁.trans hr₁R
  by_cases hN0 : N = 0
  · subst hN0
    refine ⟨fun _ => 1, fun _ _ _ => 0, fun _ _ _ => 0,
      ⟨fun _ _ => isBorelPos_one, fun _ _ => rfl, fun i => i.elim0, fun i => i.elim0,
       fun i => i.elim0, fun _ _ i => i.elim0⟩,
      fun i => i.elim0, fun i => i.elim0⟩
  have hNpos : 0 < N := Nat.pos_of_ne_zero hN0
  let i0 : Fin N := ⟨0, hNpos⟩
  let r_mid : ℝ := (r₀ + r₁) / 2
  have hr₀m : r₀ < r_mid := by dsimp only [r_mid]; linarith
  have hmid_r1 : r_mid < r₁ := by dsimp only [r_mid]; linarith
  have hmR : r_mid < R := hmid_r1.trans hr₁R
  have hmid_pos : 0 < r_mid := hr₀0.trans hr₀m
  have hdiag_rig := curved_herglotz_outerShell_borel_diagonal_rigidity_3D hR hr₀0 hr₀R hH
    hA₁ hA₂ hΦ₁ hΦ₂ hscat
  choose u hu_c hu_b hu_d using fun i => (hdiag_rig i).2.1
  have hext_all : ∀ i : Fin N,
      ∃ (uE : E3 → ℝ) (guE : E3 → E3) (DguE : E3 → E3 →L[ℝ] E3),
        ContinuousOn uE (Metric.closedBall 0 R) ∧
        (∀ x ∈ Metric.sphere (0 : E3) R, uE x = 0) ∧
        (∀ x ∈ Metric.closedBall (0 : E3) R,
          HasFDerivWithinAt uE (innerSL ℝ (guE x)) (Metric.closedBall 0 R) x) ∧
        IsC1VectorFieldOnBall guE DguE R ∧
        (∀ x : E3, r_mid ≤ ‖x‖ → uE x = u i x ∧ guE x = A₂ i i x - A₁ i i x) := fun i =>
    outerShell_potential_smooth_extension hr₀0 hr₀m hmR (hu_c i) (hu_b i) (hu_d i)
      ⟨fun x hx => ((hA₂ i i).hasFDeriv x hx).sub ((hA₁ i i).hasFDeriv x hx),
       (hA₂ i i).cont_A.sub (hA₁ i i).cont_A, (hA₂ i i).cont_DA.sub (hA₁ i i).cont_DA⟩
  choose uExt guExt DguExt huExt_c huExt_b huExt_d hDguExt huExt_eq_shell using hext_all
  -- Global `C¹` diagonal Borel gauge `D` and its inverse `Dinv`:
  let D : E3 → Matrix (Fin N) (Fin N) ℝ := fun x => Matrix.diagonal fun i => Real.exp (uExt i x)
  let gradD : Fin N → Fin N → E3 → E3 :=
    fun i j x => if i = j then Real.exp (uExt i x) • guExt i x else 0
  obtain ⟨DgradD, hD_gauge⟩ := isC1BorelGauge_diagExp huExt_c huExt_b huExt_d hDguExt
  let Dinv : E3 → Matrix (Fin N) (Fin N) ℝ :=
    fun x => Matrix.diagonal fun i => Real.exp (-(uExt i x))
  let gradDinv : Fin N → Fin N → E3 → E3 :=
    fun i j x => if i = j then Real.exp (-(uExt i x)) • (-(guExt i x)) else 0
  have hguExt_neg : ∀ i : Fin N,
      IsC1VectorFieldOnBall (fun x => -(guExt i x)) (fun x => -(DguExt i x)) R :=
    fun i => ⟨fun x hx => ((hDguExt i).hasFDeriv x hx).neg,
      (hDguExt i).cont_A.neg, (hDguExt i).cont_DA.neg⟩
  obtain ⟨DgradDinv, hDinv_gauge⟩ := isC1BorelGauge_diagExp (fun i => (huExt_c i).neg)
    (fun i x hx => by simp [huExt_b i x hx])
    (fun i x hx => by rw [map_neg]; exact (huExt_d i x hx).neg)
    hguExt_neg
  have hDDinv : ∀ x : E3, D x * Dinv x = 1 ∧ Dinv x * D x = 1 := fun x => by
    constructor
    · ext i j
      simp only [D, Dinv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs with h
      · rw [← Real.exp_add]; simp
      · rfl
    · ext i j
      simp only [D, Dinv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs with h
      · rw [← Real.exp_add]; simp
      · rfl
  have hborelInv_Dinv : ∀ x : E3, borelInv (Dinv x) = D x := fun x =>
    borelInv_eq_of_mul_eq_one (isBorelPos_diagonal fun i => Real.exp_pos _) (hDDinv x).1
  let A₂' := gaugeTransformConn Dinv (fun z => borelInv (Dinv z)) gradDinv A₂
  let Φ₂' := gaugeTransformHiggs Dinv (fun z => borelInv (Dinv z)) Φ₂
  have hA₂'_eq : ∀ i j : Fin N, ∀ x : E3,
      A₂' i j x = (if i = j then A₂ i i x - guExt i x else
        Real.exp (uExt i x - uExt j x) • A₂ i j x) := by
    intro i j x
    dsimp only [A₂', gaugeTransformConn]
    rw [hborelInv_Dinv x, Finset.sum_eq_single i]
    · simp only [D, Dinv, gradDinv, Matrix.diagonal_apply_eq]
      rw [Finset.sum_eq_single j]
      · simp only [Matrix.diagonal_apply_eq]
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte, smul_add, smul_smul, ← Real.exp_add, add_neg_cancel,
            Real.exp_zero, one_smul]
          abel
        · simp only [hij, ↓reduceIte, zero_add, smul_smul, ← Real.exp_add, sub_eq_add_neg]
      · intro l _ hlj; simp [Matrix.diagonal_apply_ne _ hlj]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    · intro k _ hki; simp [D, hki.symm]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hΦ₂'_eq : ∀ i j : Fin N, ∀ x : E3,
      Φ₂' i j x = Real.exp (uExt i x - uExt j x) * Φ₂ i j x := by
    intro i j x
    dsimp only [Φ₂', gaugeTransformHiggs]
    rw [hborelInv_Dinv x, Finset.sum_eq_single i]
    · simp only [D, Dinv, Matrix.diagonal_apply_eq]
      rw [Finset.sum_eq_single j]
      · simp only [Matrix.diagonal_apply_eq]
        rw [mul_assoc, mul_comm (Φ₂ i j x), ← mul_assoc, ← Real.exp_add, sub_eq_add_neg]
      · intro l _ hlj; simp [Matrix.diagonal_apply_ne _ hlj]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    · intro k _ hki
      exact Finset.sum_eq_zero fun l _ => by simp [D, hki.symm]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hA₂'_c1 : ∀ i j : Fin N, ∃ D2 : E3 → E3 →L[ℝ] E3, IsC1VectorFieldOnBall (A₂' i j) D2 R := by
    intro i j
    by_cases hij : i = j
    · subst hij
      refine ⟨fun x => DA₂ i i x - DguExt i x, ?_⟩
      exact ⟨fun x hx => (((hA₂ i i).hasFDeriv x hx).sub ((hDguExt i).hasFDeriv x hx)).congr
          (fun z _ => by simp [hA₂'_eq i i z]) (by simp [hA₂'_eq i i x]),
        ((hA₂ i i).cont_A.sub (hDguExt i).cont_A).congr fun x _ => by simp [hA₂'_eq i i x],
        (hA₂ i i).cont_DA.sub (hDguExt i).cont_DA⟩
    · have hexp_c : ContinuousOn (fun x => Real.exp (uExt i x - uExt j x))
          (Metric.closedBall 0 R) :=
        Real.continuous_exp.comp_continuousOn ((huExt_c i).sub (huExt_c j))
      have hexp_d : ∀ x ∈ Metric.closedBall (0 : E3) R,
          HasFDerivWithinAt (fun z => Real.exp (uExt i z - uExt j z))
            (innerSL ℝ (Real.exp (uExt i x - uExt j x) • (guExt i x - guExt j x)))
            (Metric.closedBall 0 R) x := by
        intro x hx
        rw [map_smul, map_sub]
        exact (Real.hasDerivAt_exp (uExt i x - uExt j x)).comp_hasFDerivWithinAt x
          ((huExt_d i x hx).sub (huExt_d j x hx))
      obtain ⟨D2, hD2⟩ := isC1VectorField_smul_b hexp_c
        (hexp_c.smul ((hDguExt i).cont_A.sub (hDguExt j).cont_A)) hexp_d (hA₂ i j)
      refine ⟨D2, ?_⟩
      exact ⟨fun x hx => (hD2.hasFDeriv x hx).congr
          (fun z _ => by simp [hA₂'_eq i j z, hij]) (by simp [hA₂'_eq i j x, hij]),
        hD2.cont_A.congr fun x _ => by simp [hA₂'_eq i j x, hij], hD2.cont_DA⟩
  choose DA₂' hDA₂' using hA₂'_c1
  have hsub_shell : Metric.closedBall (0 : E3) R \ Metric.ball 0 r_mid ⊆
      Metric.closedBall (0 : E3) R \ Metric.ball 0 r₀ := fun x hx =>
    ⟨hx.1, fun hb => hx.2 (Metric.ball_subset_ball (by linarith) hb)⟩
  have hΦ₂'_c : ∀ i j : Fin N,
      ContinuousOn (Φ₂' i j) (Metric.closedBall 0 R \ Metric.ball 0 r_mid) := fun i j =>
    (((Real.continuous_exp.comp_continuousOn ((huExt_c i).sub (huExt_c j))).mono
        (show Metric.closedBall (0 : E3) R \ Metric.ball 0 r_mid ⊆ Metric.closedBall 0 R from
          fun _ hx => hx.1)).mul ((hΦ₂ i j).mono hsub_shell)).congr
      fun x _ => hΦ₂'_eq i j x
  have hu₂' : IsUpperTriangularField A₂' Φ₂' (Metric.closedBall 0 R \ Metric.ball 0 r_mid) := by
    intro x hx i j hij
    obtain ⟨hA0, hΦ0⟩ := hu₂ x (hsub_shell hx) i j hij
    have hne : i ≠ j := fun h => by subst h; exact lt_irrefl _ hij
    simp [hA₂'_eq i j x, hne, hA0, hΦ₂'_eq i j x, hΦ0]
  have hdiag₂' : ∀ x ∈ Metric.closedBall (0 : E3) R \ Metric.ball 0 r_mid, ∀ i : Fin N,
      A₂' i i x = a₁ x ∧ Φ₂' i i x = φ₁ x := by
    intro x hx i
    have hxm : r_mid ≤ ‖x‖ := by
      have := hx.2; rwa [Metric.mem_ball, dist_zero_right, not_lt] at this
    simp only [hA₂'_eq i i x, ↓reduceIte, (huExt_eq_shell i x hxm).2,
      hΦ₂'_eq i i x, sub_self, Real.exp_zero, one_mul, (hdiag_rig i).1 x (hsub_shell hx)]
    obtain ⟨hA1, hΦ1⟩ := hdiag₁ x (hsub_shell hx) i
    exact ⟨by rw [← hA1]; abel, hΦ1⟩
  -- Apply D20's outer-shell theorem on `(r_mid, r₁)` to the strictly upper-triangular parts!
  choose DsA₁ hDsA₁ using strictUpperConn_isC1 hA₁
  choose DsA₂' hDsA₂' using strictUpperConn_isC1 hDA₂'
  have hsΦ₁_c := strictUpperHiggs_cont fun i j => (hΦ₁ i j).mono hsub_shell
  have hsΦ₂'_c := strictUpperHiggs_cont hΦ₂'_c
  have hsu₁ : IsStrictlyUpperTriangularField (strictUpperConn A₁) (strictUpperHiggs Φ₁)
      (Metric.closedBall 0 R \ Metric.ball 0 r_mid) := fun _ _ i j hij => by
    have hnot : ¬(i < j) := not_lt.2 hij
    simp [strictUpperConn, strictUpperHiggs, hnot]
  have hsu₂' : IsStrictlyUpperTriangularField (strictUpperConn A₂') (strictUpperHiggs Φ₂')
      (Metric.closedBall 0 R \ Metric.ball 0 r_mid) := fun _ _ i j hij => by
    have hnot : ¬(i < j) := not_lt.2 hij
    simp [strictUpperConn, strictUpperHiggs, hnot]
  have hsuA₁_ball : ∀ x ∈ Metric.closedBall (0 : E3) R,
      ∀ i j : Fin N, j.val ≤ i.val → strictUpperConn A₁ i j x = 0 := fun _ _ i j hij => by
    have hnot : ¬(i < j) := not_lt.2 hij
    simp [strictUpperConn, hnot]
  have huscat : ∀ x ∈ Metric.sphere (0 : E3) R, ∀ y ∈ Metric.sphere (0 : E3) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen n c.γ c.γ' = radialBdryDist n R x y →
        (∀ t ∈ Icc (0 : ℝ) 1, r_mid < ‖c.γ t‖) →
        unipotentParallelTransport n (strictUpperConn A₁) (strictUpperHiggs Φ₁) c 1 =
          unipotentParallelTransport n (strictUpperConn A₂') (strictUpperHiggs Φ₂') c 1 := by
    intro x hx y hy c hmin hAvoidM
    have hAvoid0 : ∀ t ∈ Icc (0 : ℝ) 1, r₀ < ‖c.γ t‖ := fun t ht => by
      have := hAvoidM t ht; linarith
    have hγ_shell : MapsTo c.γ (Icc 0 1) (Metric.closedBall 0 R \ Metric.ball 0 r_mid) :=
      fun t ht => ⟨Metric.mem_closedBall.2 (by rw [dist_zero_right]; exact c.in_ball t ht),
        by rw [Metric.mem_ball, dist_zero_right, not_lt]; exact (hAvoidM t ht).le⟩
    have hM₁_c := connHiggsMatrix_cont_of_outerShell hH.simple.cont hA₁ hΦ₁ c hAvoid0
    have hM₂_c := connHiggsMatrix_cont_of_outerShell hH.simple.cont hA₂ hΦ₂ c hAvoid0
    have hM₂'_c := connHiggsMatrix_cont_of_outerShell hH.simple.cont hDA₂' hΦ₂'_c c hAvoidM
    have hM₁_u : ∀ t ∈ Icc (0 : ℝ) 1, (connHiggsMatrix n A₁ Φ₁ c.γ c.γ' t).IsUpperTriangular :=
      fun t ht i j hij => by
        obtain ⟨hA0, hΦ0⟩ := hu₁ (c.γ t) (hsub_shell (hγ_shell ht)) i j hij
        simp [connHiggsMatrix, hA0, hΦ0]
    have hM₂_u : ∀ t ∈ Icc (0 : ℝ) 1, (connHiggsMatrix n A₂ Φ₂ c.γ c.γ' t).IsUpperTriangular :=
      fun t ht i j hij => by
        obtain ⟨hA0, hΦ0⟩ := hu₂ (c.γ t) (hsub_shell (hγ_shell ht)) i j hij
        simp [connHiggsMatrix, hA0, hΦ0]
    have hM₂'_u : ∀ t ∈ Icc (0 : ℝ) 1, (connHiggsMatrix n A₂' Φ₂' c.γ c.γ' t).IsUpperTriangular :=
      fun t ht i j hij => by
        obtain ⟨hA0, hΦ0⟩ := hu₂' (c.γ t) (hγ_shell ht) i j hij
        simp [connHiggsMatrix, hA0, hΦ0]
    have hW_eq : borelParallelTransport n A₁ Φ₁ c 1 = borelParallelTransport n A₂' Φ₂' c 1 :=
      (hscat x hx y hy c hmin hAvoid0).trans
        (borel_gauge_invariance hx hy hDinv_gauge c hM₂_c hM₂_u hM₂'_c hM₂'_u).symm
    have hθ_c : ContinuousOn (fun t => inner ℝ (a₁ (c.γ t)) (c.γ' t) +
        φ₁ (c.γ t) * n ‖c.γ t‖ * ‖c.γ' t‖) (Icc 0 1) :=
      (hM₁_c i0 i0).congr fun t ht => by
        obtain ⟨hA0, hΦ0⟩ := hdiag₁ (c.γ t) (hsub_shell (hγ_shell ht)) i0
        simp [connHiggsMatrix, hA0, hΦ0]
    rw [borelParallelTransport_eq_central_smul_unipotent hM₁_c hM₁_u
          (fun t ht => hdiag₁ (c.γ t) (hsub_shell (hγ_shell ht))) hθ_c ⟨zero_le_one, le_rfl⟩,
        borelParallelTransport_eq_central_smul_unipotent hM₂'_c hM₂'_u
          (fun t ht => hdiag₂' (c.γ t) (hγ_shell ht)) hθ_c ⟨zero_le_one, le_rfl⟩] at hW_eq
    exact smul_right_injective _ (Real.exp_pos _).ne' hW_eq
  obtain ⟨U, gradU, DgradU, hU_gauge, hU_A, hU_Φ⟩ :=
    curved_herglotz_outerShell_nonlinear_unipotent_nonAbelian_rigidity_3D hR hmid_pos hH
      hDsA₁ hDsA₂' hsΦ₁_c hsΦ₂'_c hsu₁ hsu₂' hsuA₁_ball huscat r₁ hmid_r1 hr₁R
  let G : E3 → Matrix (Fin N) (Fin N) ℝ := fun x => U x * D x
  let gradG : Fin N → Fin N → E3 → E3 :=
    fun i j x => ∑ k : Fin N, (U x i k • gradD k j x + D x k j • gradU i k x)
  obtain ⟨DgradG, hG_gauge⟩ := isC1BorelGauge_unipotent_mul_borel hU_gauge hD_gauge
  have hsub_r1 : Metric.closedBall (0 : E3) R \ Metric.ball 0 r₁ ⊆
      Metric.closedBall (0 : E3) R \ Metric.ball 0 r_mid := fun x hx =>
    ⟨hx.1, fun hb => hx.2 (Metric.ball_subset_ball hmid_r1.le hb)⟩
  refine ⟨G, gradG, DgradG, hG_gauge, ?_, ?_⟩
  · intro i j x hx
    have hUinvU : unipotentInv (U x) * U x = 1 := unipotentInv_mul (hU_gauge.unipotent x hx.1)
    have hGinv_eq : borelInv (G x) = Dinv x * unipotentInv (U x) := by
      refine borelInv_eq_of_mul_eq_one (hG_gauge.borelPos x hx.1) ?_
      calc (Dinv x * unipotentInv (U x)) * (U x * D x)
          = Dinv x * ((unipotentInv (U x) * U x) * D x) := by simp only [Matrix.mul_assoc]
        _ = Dinv x * D x := by rw [hUinvU, Matrix.one_mul]
        _ = 1 := (hDDinv x).2
    have hA1U : ∀ p q : Fin N,
        gaugeTransformConn U (fun z => unipotentInv (U z)) gradU A₁ p q x = A₂' p q x := by
      intro p q
      obtain ⟨hsplit, -⟩ := gaugeTransform_add_central (U := U)
        (Uinv := fun z => unipotentInv (U z)) (gradU := gradU) (A := A₁) (Φ := Φ₁) hUinvU
        (fun a b hab => (hu₁ x (hsub_shell (hsub_r1 hx)) a b hab).1)
        (fun a b hab => (hu₁ x (hsub_shell (hsub_r1 hx)) a b hab).2)
        (hdiag₁ x (hsub_shell (hsub_r1 hx)))
      rw [hsplit p q, hU_A p q x hx]
      rcases lt_trichotomy p q with hlt | rfl | hgt
      · simp [strictUpperConn, hlt, ne_of_lt hlt]
      · simp [strictUpperConn, (hdiag₂' x (hsub_r1 hx) p).1]
      · simp [strictUpperConn, not_lt.2 hgt.le, ne_of_gt hgt, (hu₂' x (hsub_r1 hx) p q hgt).1]
    have hcoc1 := (glN_gaugeTransform_mul (x := x) (G := U) (Ginv := fun z => unipotentInv (U z))
      (H := D) (Hinv := Dinv) (gradG := gradU) (gradH := gradD) (A := A₁) (Φ := Φ₁) hUinvU).1 i j
    have hcoc2 := (glN_gaugeTransform_mul (x := x) (G := Dinv) (Ginv := D)
      (H := D) (Hinv := Dinv) (gradG := gradDinv) (gradH := gradD) (A := A₂) (Φ := Φ₂)
      (hDDinv x).1).1 i j
    have hA2'_D : gaugeTransformConn D Dinv gradD A₂' i j x = A₂ i j x := by
      have hA2'eq : ∀ p q : Fin N, A₂' p q x = gaugeTransformConn Dinv D gradDinv A₂ p q x := by
        intro p q; dsimp only [A₂', gaugeTransformConn]; rw [hborelInv_Dinv x]
      rw [gaugeTransformConn_congr_A hA2'eq i j, hcoc2]
      have hgrad0 : ∀ k l : Fin N,
          ∑ m : Fin N, (Dinv x k m • gradD m l x + D x m l • gradDinv k m x) = 0 := by
        intro k l
        by_cases hkl : k = l
        · subst hkl
          rw [Finset.sum_eq_single k]
          · simp only [D, Dinv, gradD, gradDinv, Matrix.diagonal_apply_eq, ↓reduceIte,
              smul_smul, ← Real.exp_add, neg_add_cancel, add_neg_cancel, Real.exp_zero, one_smul,
              smul_neg, add_neg_cancel]
          · intro m _ hmk; simp [D, Dinv, hmk.symm, hmk]
          · intro hk; exact (hk (Finset.mem_univ k)).elim
        · refine Finset.sum_eq_zero fun m _ => ?_
          by_cases hkm : k = m
          · subst hkm; simp [D, gradD, gradDinv, hkl]
          · simp [Dinv, gradDinv, hkm]
      exact gaugeTransformConn_id (G := fun z => Dinv z * D z) (Ginv := fun z => Dinv z * D z)
        (hDDinv x).2 (hDDinv x).2 hgrad0 i j
    have hstep1 : gaugeTransformConn G (fun z => borelInv (G z)) gradG A₁ i j x =
        gaugeTransformConn D Dinv gradD
          (gaugeTransformConn U (fun z => unipotentInv (U z)) gradU A₁) i j x := by
      rw [hcoc1]; dsimp only [gaugeTransformConn, G, gradG]; rw [hGinv_eq]
    rw [hstep1, gaugeTransformConn_congr_A hA1U i j, hA2'_D]
  · intro i j x hx
    have hUinvU : unipotentInv (U x) * U x = 1 := unipotentInv_mul (hU_gauge.unipotent x hx.1)
    have hGinv_eq : borelInv (G x) = Dinv x * unipotentInv (U x) := by
      refine borelInv_eq_of_mul_eq_one (hG_gauge.borelPos x hx.1) ?_
      calc (Dinv x * unipotentInv (U x)) * (U x * D x)
          = Dinv x * ((unipotentInv (U x) * U x) * D x) := by simp only [Matrix.mul_assoc]
        _ = Dinv x * D x := by rw [hUinvU, Matrix.one_mul]
        _ = 1 := (hDDinv x).2
    have hΦ1U : ∀ p q : Fin N,
        gaugeTransformHiggs U (fun z => unipotentInv (U z)) Φ₁ p q x = Φ₂' p q x := by
      intro p q
      obtain ⟨-, hsplit⟩ := gaugeTransform_add_central (U := U)
        (Uinv := fun z => unipotentInv (U z)) (gradU := gradU) (A := A₁) (Φ := Φ₁) hUinvU
        (fun a b hab => (hu₁ x (hsub_shell (hsub_r1 hx)) a b hab).1)
        (fun a b hab => (hu₁ x (hsub_shell (hsub_r1 hx)) a b hab).2)
        (hdiag₁ x (hsub_shell (hsub_r1 hx)))
      rw [hsplit p q, hU_Φ p q x hx]
      rcases lt_trichotomy p q with hlt | rfl | hgt
      · simp [strictUpperHiggs, hlt, ne_of_lt hlt]
      · simp [strictUpperHiggs, (hdiag₂' x (hsub_r1 hx) p).2]
      · simp [strictUpperHiggs, not_lt.2 hgt.le, ne_of_gt hgt, (hu₂' x (hsub_r1 hx) p q hgt).2]
    have hcoc1 := (glN_gaugeTransform_mul (x := x) (G := U) (Ginv := fun z => unipotentInv (U z))
      (H := D) (Hinv := Dinv) (gradG := gradU) (gradH := gradD) (A := A₁) (Φ := Φ₁) hUinvU).2 i j
    have hstep1 : gaugeTransformHiggs G (fun z => borelInv (G z)) Φ₁ i j x =
        gaugeTransformHiggs D Dinv (gaugeTransformHiggs U (fun z => unipotentInv (U z)) Φ₁)
          i j x := by
      rw [hcoc1]; dsimp only [gaugeTransformHiggs, G]; rw [hGinv_eq]
    rw [hstep1, gaugeTransformHiggs_congr_Φ hΦ1U i j]
    dsimp only [gaugeTransformHiggs]
    rw [Finset.sum_eq_single i]
    · simp only [Dinv, Matrix.diagonal_apply_eq]
      rw [Finset.sum_eq_single j]
      · simp only [D, Matrix.diagonal_apply_eq, hΦ₂'_eq i j x]
        calc Real.exp (-(uExt i x)) * (Real.exp (uExt i x - uExt j x) * Φ₂ i j x) *
                Real.exp (uExt j x)
            = (Real.exp (-(uExt i x)) * Real.exp (uExt i x - uExt j x) * Real.exp (uExt j x)) *
                Φ₂ i j x := by ring
          _ = Φ₂ i j x := by
              rw [← Real.exp_add, ← Real.exp_add]
              have h0 : -(uExt i x) + (uExt i x - uExt j x) + uExt j x = 0 := by ring
              rw [h0, Real.exp_zero, one_mul]
      · intro l _ hlj; simp [D, Matrix.diagonal_apply_ne _ hlj]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    · intro k _ hki
      exact Finset.sum_eq_zero fun l _ => by simp [Dinv, hki.symm]
    · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- **Concrete Strongly Curved Arbitrary-Amplitude 3D Witness (`quadIndex 1 10`,
`n(r) = 1 + 10 r²`):** instantiates full nonlinear positive Borel `B_N^+(ℝ)` connection & Higgs
scattering rigidity on any ball `B_R ⊂ ℝ³` for arbitrary matrix dimension `N : ℕ`. -/
theorem quadIndex_nonlinear_borel_rigidity_3D_example {N : ℕ} {R : ℝ} (hR : 0 < R)
    {A₁ A₂ : Fin N → Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {DA₁ DA₂ : Fin N → Fin N → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    {Φ₁ Φ₂ : Fin N → Fin N → EuclideanSpace ℝ (Fin 3) → ℝ}
    {a₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {φ₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hA₁ : ∀ i j : Fin N, IsC1VectorFieldOnBall (A₁ i j) (DA₁ i j) R)
    (hA₂ : ∀ i j : Fin N, IsC1VectorFieldOnBall (A₂ i j) (DA₂ i j) R)
    (hΦ₁ : ∀ i j : Fin N, ContinuousOn (Φ₁ i j) (Metric.closedBall 0 R))
    (hΦ₂ : ∀ i j : Fin N, ContinuousOn (Φ₂ i j) (Metric.closedBall 0 R))
    (hu₁ : IsUpperTriangularField A₁ Φ₁ (Metric.closedBall 0 R))
    (hu₂ : IsUpperTriangularField A₂ Φ₂ (Metric.closedBall 0 R))
    (hdiag₁ : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, ∀ i : Fin N,
      A₁ i i x = a₁ x ∧ Φ₁ i i x = φ₁ x)
    (hscat : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen (quadIndex 1 10) c.γ c.γ' = radialBdryDist (quadIndex 1 10) R x y →
        borelParallelTransport (quadIndex 1 10) A₁ Φ₁ c 1 =
          borelParallelTransport (quadIndex 1 10) A₂ Φ₂ c 1) :
    ∃ (G : EuclideanSpace ℝ (Fin 3) → Matrix (Fin N) (Fin N) ℝ)
      (gradG : Fin N → Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (DgradG : Fin N → Fin N → EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)),
      IsC1BorelGaugeOnBall G gradG DgradG R ∧
      (∀ i j : Fin N, ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
        gaugeTransformConn G (fun z => borelInv (G z)) gradG A₁ i j x = A₂ i j x) ∧
      (∀ i j : Fin N, ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
        gaugeTransformHiggs G (fun z => borelInv (G z)) Φ₁ i j x = Φ₂ i j x) :=
  curved_herglotz_nonlinear_borel_rigidity_3D hR
    (quadIndex_isC2SimpleHerglotzRadial hR one_pos (by norm_num))
    hA₁ hA₂ hΦ₁ hΦ₂ hu₁ hu₂ hdiag₁ hscat

end MathlibExt.Analysis.Scattering.CurvedHerglotzSolvableNonAbelianRigidity3D
