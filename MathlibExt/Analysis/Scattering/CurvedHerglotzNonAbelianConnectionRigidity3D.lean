/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.CurvedHerglotzJointDopplerXRayRigidity3D
public import Mathlib.Data.Matrix.Mul

/-!
# Curved-Metric 3D Herglotz Non-Abelian Matrix Connection & Higgs Field Rigidity

(Nonlinear for unipotent `U_N`; linearised / trivial-family form for general `GL_N`.)

Proves **arbitrary-amplitude (non-near-flat) 3D curved-metric non-abelian `N × N` matrix
connection and Higgs field rigidity**—both globally on `(B_R, g₀ = n(‖x‖)² |dx|²) ⊂ ℝ³` and
locally on any outer shell `Metric.closedBall 0 R \ Metric.ball 0 r₀` (`0 < r₀ < R`)—for every
`C²` simple Herglotz radial refractive index `n` and every matrix dimension `N : ℕ`
(nonlinear for unipotent `U_N`; linearised for `GL_N`):

1. **Exact nonlinear `GL_N` parallel-transport gauge invariance & pseudolinearization identity**
   (`connHiggsMatrix`, `IsParallelTransportSol`, `gaugeTransformConn`, `gaugeTransformHiggs`,
   `nonAbelian_glN_gauge_invariance`, `nonAbelian_pseudolinearization_identity`):
   for ANY `N : ℕ`, any real Hilbert space `V`, and any `C¹` `GL_N` gauge `G` with `G|_{S²_R} = 1`,
   the gauge-transformed pair `(A^G, Φ^G) = (G⁻¹ dG + G⁻¹ A G, G⁻¹ Φ G)` leaves the nonlinear
   boundary parallel-transport scattering matrix `U(1)` strictly invariant; moreover any two pairs
   `(A₁, Φ₁)` and `(A₂, Φ₂)` satisfy the exact integral identity
   `U₁(1)⁻¹ * U₂(1) - 1 = ∫₀¹ U₁(t)⁻¹ * (M₁(t) - M₂(t)) * U₂(t) dt`.
2. **Linearized full `M_N(ℝ)` connection + Higgs rigidity & nonlinear stationary scattering
   rigidity (global and outer-shell)** (`matrixDopplerXRay`,
   `curved_herglotz_linearized_nonAbelian_rigidity_3D`,
   `curved_herglotz_outerShell_linearized_nonAbelian_rigidity_3D`,
   `curved_herglotz_stationary_nonAbelian_rigidity_3D`,
   `curved_herglotz_outerShell_stationary_nonAbelian_rigidity_3D`):
   vanishing `M_N(ℝ)` curved Doppler X-ray transform (or trivial nonlinear parallel transport for
   every small `ε` along a continuous family `U_ε → 1`) forces `Φ = 0` uniquely and `A = dU` for a
   boundary-vanishing matrix potential `U|_{S²_R} = 0` with `curl A = 0`.
3. **Exact finite-polynomial unipotent group `U_N(ℝ)` & truncating Picard parallel transport**
   (`IsStrictlyUpperTriangular`, `IsUnipotent`, `unipotentInv`, `unipotentPicard`,
   `unipotentParallelTransport`, `unipotentParallelTransport_isSol`,
   `unipotentParallelTransport_unique`, `unipotentParallelTransport_gauge_invariance`):
   for ANY strictly upper-triangular `(A, Φ)` of ARBITRARY amplitude (zero smallness!), the Picard
   iteration truncates identically at step `N`, giving the exact unique `U_N(ℝ)` fundamental matrix
   solution and polynomial inverse `unipotentInv G = ∑_{k < N} (1 - G)^k`.
4. **True finite-amplitude (NO smallness!) nonlinear unipotent `U_N(ℝ)` non-abelian connection &
   Higgs gauge equivalence on curved 3D Herglotz balls (global & outer-shell)**
   (`curved_herglotz_nonlinear_unipotent_nonAbelian_rigidity_3D`,
   `curved_herglotz_outerShell_nonlinear_unipotent_nonAbelian_rigidity_3D`):
   for arbitrary `N : ℕ`, arbitrary amplitude `C¹` strictly upper-triangular connections `A₁, A₂`
   and `C⁰` Higgs fields `Φ₁, Φ₂`, equal boundary-to-boundary nonlinear parallel-transport
   scattering matrices along all minimizing curves force the existence of a `C¹` unipotent gauge
   `G : E3 → U_N(ℝ)` with `G|_{S²_R} = 1`, `A₂ = G⁻¹ dG + G⁻¹ A₁ G`, and `Φ₂ = G⁻¹ Φ₁ G`—globally
   on `Metric.closedBall 0 R`, and locally on every outer sub-shell `Metric.closedBall 0 R \
   Metric.ball 0 r₁` (`r₀ < r₁ < R`), with exact canonical radial Picard unification on the ENTIRE
   closed outer shell `Metric.closedBall 0 R \ Metric.ball 0 r₀`!
5. **Exact interior-cloaking converse & concrete `quadIndex 1 10` witness**
   (`outerShell_nonAbelian_cloaking_converse`,
   `quadIndex_nonlinear_unipotent_nonAbelian_rigidity_3D_example`):
   arbitrary strictly upper-triangular perturbations supported inside `Metric.ball 0 r₀` produce
   identically equal nonlinear non-abelian scattering matrices along all outer-shell curves.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Set Real Filter Topology InnerProductGeometry
open MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData
  MathlibExt.Analysis.Scattering.HerglotzRadialLengthLowerBound
  MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormXRayRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzSymmetric2TensorXRayRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzLinearizedRandersRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzOuterShellXRayRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzJointDopplerXRayRigidity3D

namespace MathlibExt.Analysis.Scattering.CurvedHerglotzNonAbelianConnectionRigidity3D

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-! ## Section 1: Matrix Transport, `GL_N` Gauge Invariance & Pseudolinearization -/

omit [CompleteSpace V] in
/-- Matrix-valued connection + Higgs transport generator along a curve `(γ, γ')`:
`(M t) i j = ⟨A i j (γ t), γ' t⟩ + Φ i j (γ t) · n(‖γ t‖) · ‖γ' t‖`. -/
def connHiggsMatrix {N : ℕ} (n : ℝ → ℝ) (A : Fin N → Fin N → V → V)
    (Φ : Fin N → Fin N → V → ℝ) (γ γ' : ℝ → V) (t : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => inner ℝ (A i j (γ t)) (γ' t) + Φ i j (γ t) * n ‖γ t‖ * ‖γ' t‖

omit [CompleteSpace V] in
/-- `U : ℝ → Matrix (Fin N) (Fin N) ℝ` solves the nonlinear non-abelian parallel-transport ODE
`U'(t) + M(t) * U(t) = 0`, `U(0) = 1` along `c`. -/
def IsParallelTransportSol {N : ℕ} (n : ℝ → ℝ) (A : Fin N → Fin N → V → V)
    (Φ : Fin N → Fin N → V → ℝ) {R : ℝ} {x y : V} (c : AdmissibleRadialCurve R x y)
    (U : ℝ → Matrix (Fin N) (Fin N) ℝ) : Prop :=
  (∀ i j : Fin N, ContinuousOn (fun t => U t i j) (Icc 0 1)) ∧
    (∀ i j : Fin N, ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun s => U s i j) (-(connHiggsMatrix n A Φ c.γ c.γ' t * U t) i j) t) ∧
    U 0 = 1

omit [CompleteSpace V] in
/-- Nonlinear `GL_N` gauge transformation of a matrix connection `A`:
`A^G = G⁻¹ dG + G⁻¹ A G`, written entrywise in terms of `(G, Ginv, gradG)`. -/
def gaugeTransformConn {N : ℕ} (G Ginv : V → Matrix (Fin N) (Fin N) ℝ)
    (gradG : Fin N → Fin N → V → V) (A : Fin N → Fin N → V → V)
    (i j : Fin N) (x : V) : V :=
  ∑ k : Fin N, Ginv x i k • (gradG k j x + ∑ l : Fin N, G x l j • A k l x)

omit [CompleteSpace V] in
/-- Nonlinear `GL_N` gauge transformation of a matrix Higgs field `Φ`:
`Φ^G = G⁻¹ Φ G`, written entrywise. -/
def gaugeTransformHiggs {N : ℕ} (G Ginv : V → Matrix (Fin N) (Fin N) ℝ)
    (Φ : Fin N → Fin N → V → ℝ) (i j : Fin N) (x : V) : ℝ :=
  ∑ k : Fin N, ∑ l : Fin N, Ginv x i k * Φ k l x * G x l j

omit [CompleteSpace V] in
/-- Entrywise matrix product derivative rule for smooth curves
`A, B : ℝ → Matrix (Fin N) (Fin N) ℝ`. -/
private lemma hasDerivAt_matrix_mul {N : ℕ}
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
/-- Entrywise matrix product continuity rule on `Icc 0 1`. -/
private lemma continuousOn_matrix_mul {N : ℕ}
    {A B : ℝ → Matrix (Fin N) (Fin N) ℝ} {s : Set ℝ}
    (hA : ∀ i j : Fin N, ContinuousOn (fun t => A t i j) s)
    (hB : ∀ i j : Fin N, ContinuousOn (fun t => B t i j) s)
    (i j : Fin N) :
    ContinuousOn (fun t => (A t * B t) i j) s := by
  have h1 : ContinuousOn (fun t => ∑ k : Fin N, A t i k * B t k j) s :=
    continuousOn_finsetSum Finset.univ fun k _ => (hA i k).mul (hB k j)
  exact h1.congr fun t _ => by simp only [Matrix.mul_apply]

omit [CompleteSpace V] in
/-- Exact derivative of an inverse matrix curve `B(s) = A(s)⁻¹` on `Ioo 0 1`:
`B'(t) = - B(t) * A'(t) * B(t)`. -/
private lemma hasDerivAt_matrix_inv_of_mul_eq_one {N : ℕ}
    {A B : ℝ → Matrix (Fin N) (Fin N) ℝ} {A' : Matrix (Fin N) (Fin N) ℝ} {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1)
    (hBA : ∀ s ∈ Ioo (0 : ℝ) 1, B s * A s = 1)
    (hAB : A t * B t = 1)
    (hA : ∀ i j : Fin N, HasDerivAt (fun s => A s i j) (A' i j) t)
    (hB_diff : ∀ i j : Fin N, DifferentiableAt ℝ (fun s => B s i j) t) :
    ∀ i j : Fin N, HasDerivAt (fun s => B s i j) (-(B t * A' * B t) i j) t := by
  let B' : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j => deriv (fun s => B s i j) t
  have hB' : ∀ i j : Fin N, HasDerivAt (fun s => B s i j) (B' i j) t :=
    fun i j => (hB_diff i j).hasDerivAt
  have hmul0 : B' * A t + B t * A' = 0 := by
    ext i j
    have hd1 := hasDerivAt_matrix_mul hB' hA i j
    have hd2 : HasDerivAt (fun s => (B s * A s) i j) 0 t := by
      refine (hasDerivAt_const t ((1 : Matrix (Fin N) (Fin N) ℝ) i j)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      rw [hBA s hs]
    exact hd1.unique hd2
  have hB'_eq : B' = -(B t * A' * B t) := by
    have h1 : B' * A t = -(B t * A') := eq_neg_of_add_eq_zero_left hmul0
    calc B' = B' * 1 := (Matrix.mul_one B').symm
      _ = B' * (A t * B t) := by rw [hAB]
      _ = (B' * A t) * B t := (Matrix.mul_assoc B' (A t) (B t)).symm
      _ = (-(B t * A')) * B t := by rw [h1]
      _ = -(B t * A' * B t) := Matrix.neg_mul _ _
  intro i j
  have h := hB' i j
  rwa [hB'_eq, Matrix.neg_apply] at h

omit [CompleteSpace V] in
/-- **Exact nonlinear `GL_N` gauge invariance of curved parallel-transport scattering data:**
For any `N : ℕ`, any `C¹` `GL_N` gauge transformation `(G, Ginv)` with `G x = 1` and `G y = 1`,
and any solution `U` of `U'(t) + M(t) U(t) = 0, U(0) = 1` along `c`, the gauge-transformed matrix
`V(t) = Ginv(c.γ t) * U(t) * G(x)` solves the parallel-transport ODE for `(A^G, Φ^G)` AND has
**identical boundary scattering matrix `V(1) = U(1)`**! -/
theorem nonAbelian_glN_gauge_invariance {N : ℕ} {n : ℝ → ℝ} {R : ℝ} {x y : V}
    {A : Fin N → Fin N → V → V} {Φ : Fin N → Fin N → V → ℝ}
    {G Ginv : V → Matrix (Fin N) (Fin N) ℝ} {gradG : Fin N → Fin N → V → V}
    {c : AdmissibleRadialCurve R x y} {U : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (hU : IsParallelTransportSol n A Φ c U)
    (hGinv_c : ∀ i j : Fin N, ContinuousOn (fun t => Ginv (c.γ t) i j) (Icc 0 1))
    (hG_inv : ∀ t ∈ Icc (0 : ℝ) 1,
      G (c.γ t) * Ginv (c.γ t) = 1 ∧ Ginv (c.γ t) * G (c.γ t) = 1)
    (hG_d : ∀ i j : Fin N, ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun s => G (c.γ s) i j) (inner ℝ (gradG i j (c.γ t)) (c.γ' t)) t)
    (hGinv_diff : ∀ i j : Fin N, ∀ t ∈ Ioo (0 : ℝ) 1,
      DifferentiableAt ℝ (fun s => Ginv (c.γ s) i j) t)
    (hGx : G x = 1) (hGy : G y = 1) :
    IsParallelTransportSol n (gaugeTransformConn G Ginv gradG A)
      (gaugeTransformHiggs G Ginv Φ) c (fun t => Ginv (c.γ t) * U t * G x) ∧
      (Ginv (c.γ 1) * U 1 * G x) = U 1 := by
  have hGx_inv : Ginv x = 1 := by
    have h0 := (hG_inv 0 ⟨le_rfl, zero_le_one⟩).1
    rw [c.start_eq, hGx, Matrix.one_mul] at h0; exact h0
  have hGy_inv : Ginv y = 1 := by
    have h1 := (hG_inv 1 ⟨zero_le_one, le_rfl⟩).1
    rw [c.end_eq, hGy, Matrix.one_mul] at h1; exact h1
  have hV_eq : ∀ t : ℝ, Ginv (c.γ t) * U t * G x = Ginv (c.γ t) * U t := fun t => by
    rw [hGx, Matrix.mul_one]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro i j
    exact (continuousOn_matrix_mul hGinv_c hU.1 i j).congr fun t _ => by dsimp only; rw [hV_eq t]
  · intro i j t ht
    have htI : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    let dG : Matrix (Fin N) (Fin N) ℝ :=
      Matrix.of fun k l => inner ℝ (gradG k l (c.γ t)) (c.γ' t)
    have hGinv_d := hasDerivAt_matrix_inv_of_mul_eq_one ht
      (fun s hs => (hG_inv s (Ioo_subset_Icc_self hs)).2) (hG_inv t htI).1
      (fun k l => hG_d k l t ht) (fun k l => hGinv_diff k l t ht)
    have hd_prod := hasDerivAt_matrix_mul hGinv_d (fun k l => hU.2.1 k l t ht) i j
    have hd_V : HasDerivAt (fun s => (Ginv (c.γ s) * U s * G x) i j)
        ((-(Ginv (c.γ t) * dG * Ginv (c.γ t)) * U t +
          Ginv (c.γ t) * -(connHiggsMatrix n A Φ c.γ c.γ' t * U t)) i j) t := by
      refine hd_prod.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
      dsimp only; rw [hV_eq s]
    refine hd_V.congr_deriv ?_
    have hMG : connHiggsMatrix n (gaugeTransformConn G Ginv gradG A)
          (gaugeTransformHiggs G Ginv Φ) c.γ c.γ' t =
        Ginv (c.γ t) * dG + Ginv (c.γ t) * connHiggsMatrix n A Φ c.γ c.γ' t * G (c.γ t) := by
      ext a b
      simp only [connHiggsMatrix, gaugeTransformConn, gaugeTransformHiggs, dG, Matrix.of_apply,
        Matrix.add_apply, Matrix.mul_apply, sum_inner, real_inner_smul_left, inner_add_left]
      have hsum1 : ∑ k : Fin N, Ginv (c.γ t) a k *
            (inner ℝ (gradG k b (c.γ t)) (c.γ' t) +
              ∑ l : Fin N, G (c.γ t) l b * inner ℝ (A k l (c.γ t)) (c.γ' t)) =
          (∑ k : Fin N, Ginv (c.γ t) a k * inner ℝ (gradG k b (c.γ t)) (c.γ' t)) +
          ∑ l : Fin N, ∑ k : Fin N,
            Ginv (c.γ t) a k * inner ℝ (A k l (c.γ t)) (c.γ' t) * G (c.γ t) l b := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
      have hsum2 : (∑ k : Fin N, ∑ l : Fin N,
            Ginv (c.γ t) a k * Φ k l (c.γ t) * G (c.γ t) l b) * n ‖c.γ t‖ * ‖c.γ' t‖ =
          ∑ l : Fin N, ∑ k : Fin N,
            Ginv (c.γ t) a k * (Φ k l (c.γ t) * n ‖c.γ t‖ * ‖c.γ' t‖) * G (c.γ t) l b := by
        rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
      have hsum3 : ∑ l : Fin N, (∑ k : Fin N, Ginv (c.γ t) a k *
            (inner ℝ (A k l (c.γ t)) (c.γ' t) + Φ k l (c.γ t) * n ‖c.γ t‖ * ‖c.γ' t‖)) *
            G (c.γ t) l b =
          (∑ l : Fin N, ∑ k : Fin N,
            Ginv (c.γ t) a k * inner ℝ (A k l (c.γ t)) (c.γ' t) * G (c.γ t) l b) +
          (∑ l : Fin N, ∑ k : Fin N,
            Ginv (c.γ t) a k * (Φ k l (c.γ t) * n ‖c.γ t‖ * ‖c.γ' t‖) * G (c.γ t) l b) := by
        simp_rw [Finset.sum_mul]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hsum1, hsum2, hsum3]; ring
    have hmat : -(Ginv (c.γ t) * dG * Ginv (c.γ t)) * U t +
          Ginv (c.γ t) * -(connHiggsMatrix n A Φ c.γ c.γ' t * U t) =
        -(connHiggsMatrix n (gaugeTransformConn G Ginv gradG A)
          (gaugeTransformHiggs G Ginv Φ) c.γ c.γ' t * (Ginv (c.γ t) * U t * G x)) := by
      rw [hMG, hV_eq t, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_neg]
      have h1 : Ginv (c.γ t) * connHiggsMatrix n A Φ c.γ c.γ' t * G (c.γ t) *
          (Ginv (c.γ t) * U t) = Ginv (c.γ t) * (connHiggsMatrix n A Φ c.γ c.γ' t * U t) := by
        calc Ginv (c.γ t) * connHiggsMatrix n A Φ c.γ c.γ' t * G (c.γ t) * (Ginv (c.γ t) * U t)
            = Ginv (c.γ t) * connHiggsMatrix n A Φ c.γ c.γ' t *
                ((G (c.γ t) * Ginv (c.γ t)) * U t) := by simp only [Matrix.mul_assoc]
          _ = Ginv (c.γ t) * (connHiggsMatrix n A Φ c.γ c.γ' t * U t) := by
              rw [(hG_inv t htI).1, Matrix.one_mul, Matrix.mul_assoc]
      rw [h1, neg_add]; simp only [Matrix.mul_assoc]
    rw [← Matrix.neg_apply, ← hmat]
  · dsimp only; rw [hV_eq 0, c.start_eq, hGx_inv, hU.2.2, Matrix.mul_one]
  · rw [hV_eq 1, c.end_eq, hGy_inv, Matrix.one_mul]

omit [CompleteSpace V] in
/-- **Exact nonlinear pseudolinearization identity for curved `GL_N` parallel transport:**
For ANY two matrix connection–Higgs pairs `(A₁, Φ₁)` and `(A₂, Φ₂)` with fundamental solutions
`U₁, U₂` (`W₁ = U₁⁻¹`), for every entry `(i, j)`:
`(W₁ 1 * U₂ 1 - 1) i j = ∫₀¹ (W₁ t * (M₁ t - M₂ t) * U₂ t) i j dt`. -/
theorem nonAbelian_pseudolinearization_identity {N : ℕ} {n : ℝ → ℝ} {R : ℝ} {x y : V}
    {A₁ A₂ : Fin N → Fin N → V → V} {Φ₁ Φ₂ : Fin N → Fin N → V → ℝ}
    {c : AdmissibleRadialCurve R x y}
    {U₁ W₁ U₂ : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (hU₁ : IsParallelTransportSol n A₁ Φ₁ c U₁)
    (hU₂ : IsParallelTransportSol n A₂ Φ₂ c U₂)
    (hW₁_c : ∀ i j : Fin N, ContinuousOn (fun t => W₁ t i j) (Icc 0 1))
    (hW₁_inv : ∀ t ∈ Icc (0 : ℝ) 1, W₁ t * U₁ t = 1 ∧ U₁ t * W₁ t = 1)
    (hW₁_diff : ∀ i j : Fin N, ∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ (fun s => W₁ s i j) t)
    (hM₁_c : ∀ i j : Fin N, ContinuousOn (fun t => connHiggsMatrix n A₁ Φ₁ c.γ c.γ' t i j)
      (Icc 0 1))
    (hM₂_c : ∀ i j : Fin N, ContinuousOn (fun t => connHiggsMatrix n A₂ Φ₂ c.γ c.γ' t i j)
      (Icc 0 1))
    (i j : Fin N) :
    (W₁ 1 * U₂ 1 - 1) i j =
      ∫ t in (0 : ℝ)..1,
        (W₁ t * (connHiggsMatrix n A₁ Φ₁ c.γ c.γ' t -
          connHiggsMatrix n A₂ Φ₂ c.γ c.γ' t) * U₂ t) i j := by
  let M₁ := connHiggsMatrix n A₁ Φ₁ c.γ c.γ'
  let M₂ := connHiggsMatrix n A₂ Φ₂ c.γ c.γ'
  have hF_c : ContinuousOn (fun t => (W₁ t * U₂ t) i j) (Icc 0 1) :=
    continuousOn_matrix_mul hW₁_c hU₂.1 i j
  have hF_d : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun s => (W₁ s * U₂ s) i j) ((W₁ t * (M₁ t - M₂ t) * U₂ t) i j) t := by
    intro t ht
    have htI := Ioo_subset_Icc_self ht
    have hU₁_d : ∀ k l : Fin N,
        HasDerivAt (fun s => U₁ s k l) ((-(M₁ t * U₁ t)) k l) t := fun k l => by
      simpa only [Matrix.neg_apply] using hU₁.2.1 k l t ht
    have hU₂_d : ∀ k l : Fin N,
        HasDerivAt (fun s => U₂ s k l) ((-(M₂ t * U₂ t)) k l) t := fun k l => by
      simpa only [Matrix.neg_apply] using hU₂.2.1 k l t ht
    have hW₁_d := hasDerivAt_matrix_inv_of_mul_eq_one ht
      (fun s hs => (hW₁_inv s (Ioo_subset_Icc_self hs)).1) (hW₁_inv t htI).2
      hU₁_d (fun k l => hW₁_diff k l t ht)
    have hW₁_d' : ∀ k l : Fin N, HasDerivAt (fun s => W₁ s k l) ((W₁ t * M₁ t) k l) t := by
      intro k l
      refine (hW₁_d k l).congr_deriv ?_
      have hmat : -(W₁ t * -(M₁ t * U₁ t) * W₁ t) = W₁ t * M₁ t := by
        rw [Matrix.mul_neg, Matrix.neg_mul, neg_neg]
        calc W₁ t * (M₁ t * U₁ t) * W₁ t = W₁ t * M₁ t * (U₁ t * W₁ t) := by
              simp only [Matrix.mul_assoc]
          _ = W₁ t * M₁ t := by rw [(hW₁_inv t htI).2, Matrix.mul_one]
      exact congr_fun (congr_fun hmat k) l
    refine (hasDerivAt_matrix_mul hW₁_d' hU₂_d i j).congr_deriv ?_
    have hmat : W₁ t * M₁ t * U₂ t + W₁ t * -(M₂ t * U₂ t) = W₁ t * (M₁ t - M₂ t) * U₂ t := by
      calc W₁ t * M₁ t * U₂ t + W₁ t * -(M₂ t * U₂ t)
          = W₁ t * M₁ t * U₂ t - W₁ t * M₂ t * U₂ t := by
              simp only [Matrix.mul_neg, sub_eq_add_neg, Matrix.mul_assoc]
        _ = W₁ t * (M₁ t - M₂ t) * U₂ t := by rw [Matrix.mul_sub, Matrix.sub_mul]
    exact congr_fun (congr_fun hmat i) j
  have hMdiff_c : ∀ k l : Fin N, ContinuousOn (fun t => (M₁ t - M₂ t) k l) (Icc 0 1) :=
    fun k l => (hM₁_c k l).sub (hM₂_c k l)
  have hf_int : IntervalIntegrable (fun t => (W₁ t * (M₁ t - M₂ t) * U₂ t) i j) volume 0 1 :=
    (continuousOn_matrix_mul (continuousOn_matrix_mul hW₁_c hMdiff_c) hU₂.1
      i j).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hF_c
    (fun t ht => hF_d t ht) hf_int
  have hW₁_0 : W₁ 0 = 1 := by
    have h0 := (hW₁_inv 0 ⟨le_rfl, zero_le_one⟩).1
    rw [hU₁.2.2, Matrix.mul_one] at h0; exact h0
  rw [hftc, hW₁_0, hU₂.2.2, Matrix.one_mul, Matrix.sub_apply]

/-! ## Section 2: Linearized Full `M_N(ℝ)` Connection + Higgs & Nonlinear Stationary Rigidity -/

omit [CompleteSpace V] in
/-- Matrix-valued curved Doppler X-ray transform `(I_0 Φ + I_1 A)_{i,j}` along `(γ, γ')`. -/
def matrixDopplerXRay {N : ℕ} (n : ℝ → ℝ) (Φ : Fin N → Fin N → V → ℝ)
    (A : Fin N → Fin N → V → V) (γ γ' : ℝ → V) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => dopplerXRay n (Φ i j) (A i j) γ γ'

omit [CompleteSpace V] in
/-- Each entry of `∫₀¹ connHiggsMatrix n A Φ c.γ c.γ' t dt` equals `matrixDopplerXRay n Φ A`. -/
theorem integral_connHiggsMatrix_eq_matrixDopplerXRay {N : ℕ} {n : ℝ → ℝ} {R : ℝ} {x y : V}
    {A : Fin N → Fin N → V → V} {Φ : Fin N → Fin N → V → ℝ}
    (hn : ContinuousOn n (Icc 0 R)) (c : AdmissibleRadialCurve R x y)
    (hA_c : ∀ i j : Fin N, ContinuousOn (fun t => A i j (c.γ t)) (Icc 0 1))
    (hΦ_c : ∀ i j : Fin N, ContinuousOn (fun t => Φ i j (c.γ t)) (Icc 0 1))
    (i j : Fin N) :
    ∫ t in (0 : ℝ)..1, connHiggsMatrix n A Φ c.γ c.γ' t i j =
      matrixDopplerXRay n Φ A c.γ c.γ' i j := by
  have hγ_c : ContinuousOn c.γ (Icc 0 1) := fun t ht => (c.hasDeriv t ht).continuousWithinAt
  have hnγ_c : ContinuousOn (fun t => n ‖c.γ t‖) (Icc 0 1) :=
    hn.comp hγ_c.norm fun t ht => ⟨norm_nonneg _, c.in_ball t ht⟩
  have hiA : IntervalIntegrable (fun t => inner ℝ (A i j (c.γ t)) (c.γ' t)) volume 0 1 :=
    (ContinuousOn.inner (𝕜 := ℝ) (hA_c i j) c.cont_deriv).intervalIntegrable_of_Icc
      (μ := volume) zero_le_one
  have hiΦ : IntervalIntegrable (fun t => Φ i j (c.γ t) * n ‖c.γ t‖ * ‖c.γ' t‖) volume 0 1 :=
    (((hΦ_c i j).mul hnγ_c).mul c.cont_deriv.norm).intervalIntegrable_of_Icc
      (μ := volume) zero_le_one
  simp only [connHiggsMatrix, matrixDopplerXRay, dopplerXRay, geodesicXRayIntegral,
    oneFormXRayIntegral, Matrix.of_apply]
  rw [intervalIntegral.integral_add hiA hiΦ, add_comm]

/-- **Global 3D arbitrary-amplitude curved-metric linearized full `M_N(ℝ)` connection + Higgs
rigidity:** If `matrixDopplerXRay n Φ A = 0` along every boundary-to-boundary minimizing `C¹`
curve in `(B_R, n(‖x‖)² |dx|²)`, then `Φ ≡ 0` uniquely on `Metric.closedBall 0 R`, `A = dU` on
`Metric.ball 0 R` for a continuous matrix potential `U : E3 → Matrix (Fin N) (Fin N) ℝ` with
`U|_{S²_R} = 0`, and `curl (A i j) = 0` everywhere on `Metric.closedBall 0 R`. -/
theorem curved_herglotz_linearized_nonAbelian_rigidity_3D {N : ℕ} {n : ℝ → ℝ} {R : ℝ}
    {Φ : Fin N → Fin N → EuclideanSpace ℝ (Fin 3) → ℝ}
    {A : Fin N → Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {DA : Fin N → Fin N → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hR : 0 < R) (hH : IsC2SimpleHerglotzRadial n R)
    (hΦ : ∀ i j : Fin N, ContinuousOn (Φ i j) (Metric.closedBall 0 R))
    (hA : ∀ i j : Fin N, IsC1VectorFieldOnBall (A i j) (DA i j) R)
    (hxray : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen n c.γ c.γ' = radialBdryDist n R x y →
        matrixDopplerXRay n Φ A c.γ c.γ' = 0) :
    (∀ i j : Fin N, ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, Φ i j x = 0) ∧
      (∃ U : EuclideanSpace ℝ (Fin 3) → Matrix (Fin N) (Fin N) ℝ,
        (∀ i j : Fin N, ContinuousOn (fun x => U x i j) (Metric.closedBall 0 R)) ∧
        (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, U x = 0) ∧
        (∀ i j : Fin N, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R,
          HasFDerivAt (fun z => U z i j) (innerSL ℝ (A i j x)) x)) ∧
      (∀ i j : Fin N, ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
        ∀ w₁ w₂ : EuclideanSpace ℝ (Fin 3),
          inner ℝ (DA i j x w₁) w₂ = inner ℝ (DA i j x w₂) w₁) := by
  have hentry : ∀ i j : Fin N,
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, Φ i j x = 0) ∧
      ((∃ φ : EuclideanSpace ℝ (Fin 3) → ℝ,
        ContinuousOn φ (Metric.closedBall 0 R) ∧
        (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, φ x = 0) ∧
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R,
          HasFDerivAt φ (innerSL ℝ (A i j x)) x)) ∧
        (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
          ∀ w₁ w₂ : EuclideanSpace ℝ (Fin 3),
            inner ℝ (DA i j x w₁) w₂ = inner ℝ (DA i j x w₂) w₁)) := by
    intro i j
    refine curved_herglotz_joint_doppler_xray_rigidity_3D hR hH (hΦ i j) (hA i j) ?_
    intro x hx y hy c hmin
    have h0 := congr_fun (congr_fun (hxray x hx y hy c hmin) i) j
    simpa [matrixDopplerXRay] using h0
  choose φ hφ_c hφ_bdry hφ_d using fun i j => (hentry i j).2.1
  refine ⟨fun i j => (hentry i j).1, ⟨fun x => Matrix.of fun i j => φ i j x,
    fun i j => hφ_c i j, fun x hx => by ext i j; exact hφ_bdry i j x hx,
    fun i j x hx => hφ_d i j x hx⟩, fun i j => (hentry i j).2.2⟩

/-- **Local outer-shell 3D arbitrary-amplitude curved-metric linearized full `M_N(ℝ)` connection +
Higgs rigidity:** From minimizing curves avoiding `Metric.closedBall 0 r₀` ONLY (`Φ` continuous
ONLY on `Metric.closedBall 0 R \ Metric.ball 0 r₀`, arbitrary inside `Metric.ball 0 r₀`), `Φ ≡ 0`
on `Metric.closedBall 0 R \ Metric.ball 0 r₀`, `A = dU` on `Metric.ball 0 R \ Metric.closedBall 0
r₀` (`U|_{S²_R} = 0`), and `curl A = 0` on `Metric.closedBall 0 R \ Metric.ball 0 r₀`. -/
theorem curved_herglotz_outerShell_linearized_nonAbelian_rigidity_3D {N : ℕ} {n : ℝ → ℝ}
    {R r₀ : ℝ} {Φ : Fin N → Fin N → EuclideanSpace ℝ (Fin 3) → ℝ}
    {A : Fin N → Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {DA : Fin N → Fin N → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hR : 0 < R) (hr₀0 : 0 < r₀) (hr₀R : r₀ < R) (hH : IsC2SimpleHerglotzRadial n R)
    (hΦ : ∀ i j : Fin N, ContinuousOn (Φ i j) (Metric.closedBall 0 R \ Metric.ball 0 r₀))
    (hA : ∀ i j : Fin N, IsC1VectorFieldOnBall (A i j) (DA i j) R)
    (hxray : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen n c.γ c.γ' = radialBdryDist n R x y →
        (∀ t ∈ Icc (0 : ℝ) 1, r₀ < ‖c.γ t‖) →
        matrixDopplerXRay n Φ A c.γ c.γ' = 0) :
    (∀ i j : Fin N, ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.ball 0 r₀,
      Φ i j x = 0) ∧
      (∃ U : EuclideanSpace ℝ (Fin 3) → Matrix (Fin N) (Fin N) ℝ,
        (∀ i j : Fin N,
          ContinuousOn (fun x => U x i j) (Metric.closedBall 0 R \ Metric.ball 0 r₀)) ∧
        (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, U x = 0) ∧
        (∀ i j : Fin N,
          ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.closedBall 0 r₀,
            HasFDerivAt (fun z => U z i j) (innerSL ℝ (A i j x)) x)) ∧
      (∀ i j : Fin N, ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.ball 0 r₀,
        ∀ w₁ w₂ : EuclideanSpace ℝ (Fin 3),
          inner ℝ (DA i j x w₁) w₂ = inner ℝ (DA i j x w₂) w₁) := by
  have hentry : ∀ i j : Fin N,
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.ball 0 r₀,
        Φ i j x = 0) ∧
      ((∃ φ : EuclideanSpace ℝ (Fin 3) → ℝ,
        ContinuousOn φ (Metric.closedBall 0 R \ Metric.ball 0 r₀) ∧
        (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, φ x = 0) ∧
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.closedBall 0 r₀,
          HasFDerivAt φ (innerSL ℝ (A i j x)) x)) ∧
        (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.ball 0 r₀,
          ∀ w₁ w₂ : EuclideanSpace ℝ (Fin 3),
            inner ℝ (DA i j x w₁) w₂ = inner ℝ (DA i j x w₂) w₁)) := by
    intro i j
    refine curved_herglotz_outerShell_joint_doppler_xray_rigidity_3D hR hr₀0 hr₀R hH (hΦ i j)
      (hA i j) ?_
    intro x hx y hy c hmin hAvoid
    have h0 := congr_fun (congr_fun (hxray x hx y hy c hmin hAvoid) i) j
    simpa [matrixDopplerXRay] using h0
  choose φ hφ_c hφ_bdry hφ_d using fun i j => (hentry i j).2.1
  refine ⟨fun i j => (hentry i j).1, ⟨fun x => Matrix.of fun i j => φ i j x,
    fun i j => hφ_c i j, fun x hx => by ext i j; exact hφ_bdry i j x hx,
    fun i j x hx => hφ_d i j x hx⟩, fun i j => (hentry i j).2.2⟩

omit [CompleteSpace V] in
/-- **First-order linearized scattering extraction along a 1-parameter `GL_N` family:**
If for all small `ε ≠ 0` the scaled pair `(ε • A, ε • Φ)` admits a parallel-transport solution
`U_ε` with trivial scattering matrix `U_ε(1) = 1` and uniform limit `U_ε(t) → 1` as `ε → 0`, then
`matrixDopplerXRay n Φ A c.γ c.γ' = 0`! -/
theorem matrixDopplerXRay_eq_zero_of_trivial_family {N : ℕ} {n : ℝ → ℝ} {R : ℝ} {x y : V}
    {A : Fin N → Fin N → V → V} {Φ : Fin N → Fin N → V → ℝ}
    (hn : ContinuousOn n (Icc 0 R)) (c : AdmissibleRadialCurve R x y)
    (hA_c : ∀ i j : Fin N, ContinuousOn (fun t => A i j (c.γ t)) (Icc 0 1))
    (hΦ_c : ∀ i j : Fin N, ContinuousOn (fun t => Φ i j (c.γ t)) (Icc 0 1))
    {U : ℝ → ℝ → Matrix (Fin N) (Fin N) ℝ}
    (hsol : ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
      IsParallelTransportSol n (fun i j z => ε • A i j z) (fun i j z => ε * Φ i j z) c (U ε) ∧
        U ε 1 = 1)
    (hlim : ∀ δ > 0, ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ i j : Fin N, |U ε t i j - (1 : Matrix (Fin N) (Fin N) ℝ) i j| < δ) :
    matrixDopplerXRay n Φ A c.γ c.γ' = 0 := by
  have hγ_c : ContinuousOn c.γ (Icc 0 1) := fun t ht => (c.hasDeriv t ht).continuousWithinAt
  have hnγ_c : ContinuousOn (fun t => n ‖c.γ t‖) (Icc 0 1) :=
    hn.comp hγ_c.norm fun t ht => ⟨norm_nonneg _, c.in_ball t ht⟩
  have hM_c : ∀ i j : Fin N, ContinuousOn (fun t => connHiggsMatrix n A Φ c.γ c.γ' t i j)
      (Icc 0 1) := fun i j =>
    (ContinuousOn.inner (𝕜 := ℝ) (hA_c i j) c.cont_deriv).add
      (((hΦ_c i j).mul hnγ_c).mul c.cont_deriv.norm)
  have hM_scale : ∀ (ε t : ℝ),
      connHiggsMatrix n (fun i j z => ε • A i j z) (fun i j z => ε * Φ i j z) c.γ c.γ' t =
        ε • connHiggsMatrix n A Φ c.γ c.γ' t := fun ε t => by
    ext i j
    simp only [connHiggsMatrix, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, inner_smul_left,
      conj_trivial]
    ring
  obtain ⟨B0, hB0⟩ : ∃ B0 : ℝ, 0 < B0 ∧ ∀ i j : Fin N, ∀ t ∈ Icc (0 : ℝ) 1,
      |connHiggsMatrix n A Φ c.γ c.γ' t i j| ≤ B0 := by
    have hbd : ∀ p : Fin N × Fin N, ∃ C : ℝ, ∀ t ∈ Icc (0 : ℝ) 1,
        |connHiggsMatrix n A Φ c.γ c.γ' t p.1 p.2| ≤ C := fun p => by
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hM_c p.1 p.2)
      exact ⟨C, fun t ht => by simpa [Real.norm_eq_abs] using hC t ht⟩
    choose C hC using hbd
    have hnn : 0 ≤ ∑ p : Fin N × Fin N, max (C p) 0 :=
      Finset.sum_nonneg fun p _ => le_max_right _ _
    refine ⟨(∑ p : Fin N × Fin N, max (C p) 0) + 1, by linarith, fun i j t ht => ?_⟩
    have hle : max (C (i, j)) 0 ≤ ∑ p : Fin N × Fin N, max (C p) 0 :=
      Finset.single_le_sum (fun p _ => le_max_right (C p) 0) (Finset.mem_univ (i, j))
    linarith [hC (i, j) t ht, le_max_left (C (i, j)) 0]
  ext i j
  rw [Matrix.zero_apply, ← integral_connHiggsMatrix_eq_matrixDopplerXRay hn c hA_c hΦ_c i j]
  by_contra hne
  set val := ∫ t in (0 : ℝ)..1, connHiggsMatrix n A Φ c.γ c.γ' t i j
  have hval_pos : 0 < |val| := abs_pos.2 hne
  let δ : ℝ := |val| / (2 * ((N : ℝ) + 1) * B0)
  have hδ_pos : 0 < δ := by
    have hB0_pos : 0 < B0 := hB0.1
    have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    exact div_pos hval_pos (by positivity)
  have hev := (hsol.and (hlim δ hδ_pos)).and self_mem_nhdsWithin
  obtain ⟨ε, ⟨⟨hUε, hUε1⟩, hUε_close⟩, hε_ne⟩ := hev.exists
  have htriv : IsParallelTransportSol (N := N) n (fun _ _ _ => (0 : V)) (fun _ _ _ => (0 : ℝ)) c
      (fun _ => (1 : Matrix (Fin N) (Fin N) ℝ)) := by
    refine ⟨fun _ _ => continuousOn_const, fun a b t _ => ?_, rfl⟩
    have h0 : connHiggsMatrix (N := N) n (fun _ _ _ => (0 : V))
        (fun _ _ _ => (0 : ℝ)) c.γ c.γ' t = 0 := by
      ext p q; simp [connHiggsMatrix]
    exact (hasDerivAt_const t ((1 : Matrix (Fin N) (Fin N) ℝ) a b)).congr_deriv
      (by rw [h0, Matrix.zero_mul, Matrix.zero_apply, neg_zero])
  have hM0_c : ∀ a b : Fin N,
      ContinuousOn (fun t => connHiggsMatrix n (fun _ _ _ => (0 : V))
        (fun _ _ _ => (0 : ℝ)) c.γ c.γ' t a b) (Icc 0 1) := fun a b =>
    (continuousOn_const (c := (0 : ℝ))).congr fun t _ => by simp [connHiggsMatrix]
  have hMε_c : ∀ a b : Fin N,
      ContinuousOn (fun t => connHiggsMatrix n (fun i j z => ε • A i j z)
        (fun i j z => ε * Φ i j z) c.γ c.γ' t a b) (Icc 0 1) := fun a b =>
    ((continuousOn_const (c := ε)).mul (hM_c a b)).congr fun t _ => by
      rw [hM_scale, Matrix.smul_apply, smul_eq_mul]; rfl
  have hid := nonAbelian_pseudolinearization_identity
    (W₁ := fun _ => (1 : Matrix (Fin N) (Fin N) ℝ)) htriv hUε (fun _ _ => continuousOn_const)
    (fun _ _ => ⟨Matrix.one_mul 1, Matrix.one_mul 1⟩) (fun _ _ _ _ => differentiableAt_const _)
    hM0_c hMε_c i j
  rw [hUε1, Matrix.one_mul, sub_self, Matrix.zero_apply] at hid
  have h0M : ∀ t : ℝ, connHiggsMatrix (N := N) n (fun _ _ _ => (0 : V)) (fun _ _ _ => (0 : ℝ))
      c.γ c.γ' t = (0 : Matrix (Fin N) (Fin N) ℝ) := fun t => by ext a b; simp [connHiggsMatrix]
  have hcongr : ∫ t in (0 : ℝ)..1,
      (((1 : Matrix (Fin N) (Fin N) ℝ) *
        (connHiggsMatrix (N := N) n (fun _ _ _ => (0 : V)) (fun _ _ _ => (0 : ℝ)) c.γ c.γ' t -
          connHiggsMatrix n (fun i j z => ε • A i j z) (fun i j z => ε * Φ i j z) c.γ c.γ' t) *
        U ε t) : Matrix (Fin N) (Fin N) ℝ) i j =
      (-ε) * ∫ t in (0 : ℝ)..1, (connHiggsMatrix n A Φ c.γ c.γ' t * U ε t) i j := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [h0M t, zero_sub, hM_scale ε t, Matrix.one_mul, Matrix.neg_mul, smul_mul_assoc,
      Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hcongr] at hid
  have hint_zero : ∫ t in (0 : ℝ)..1, (connHiggsMatrix n A Φ c.γ c.γ' t * U ε t) i j = 0 :=
    (mul_eq_zero.1 hid.symm).resolve_left (neg_ne_zero.2 hε_ne)
  have hi_M : IntervalIntegrable (fun t => connHiggsMatrix n A Φ c.γ c.γ' t i j) volume 0 1 :=
    (hM_c i j).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hi_MU : IntervalIntegrable (fun t => (connHiggsMatrix n A Φ c.γ c.γ' t * U ε t) i j)
      volume 0 1 :=
    (continuousOn_matrix_mul hM_c hUε.1 i j).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hdiff_eq : val = ∫ t in (0 : ℝ)..1,
      (connHiggsMatrix n A Φ c.γ c.γ' t * (1 - U ε t)) i j := by
    dsimp only [val]
    have hsub := intervalIntegral.integral_sub hi_M hi_MU
    rw [hint_zero, sub_zero] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply]
  have hbd_int : |val| ≤ (N : ℝ) * B0 * δ := by
    rw [hdiff_eq]
    have hle := intervalIntegral.abs_integral_le_integral_abs (μ := volume) zero_le_one
      (f := fun t => (connHiggsMatrix n A Φ c.γ c.γ' t * (1 - U ε t)) i j)
    refine hle.trans ?_
    have hpt : ∀ t ∈ Icc (0 : ℝ) 1,
        |(connHiggsMatrix n A Φ c.γ c.γ' t * (1 - U ε t)) i j| ≤ (N : ℝ) * B0 * δ := by
      intro t ht
      rw [Matrix.mul_apply]
      simp only [Matrix.sub_apply]
      calc |∑ k : Fin N, connHiggsMatrix n A Φ c.γ c.γ' t i k *
              ((1 : Matrix (Fin N) (Fin N) ℝ) k j - U ε t k j)|
          ≤ ∑ k : Fin N, |connHiggsMatrix n A Φ c.γ c.γ' t i k *
              ((1 : Matrix (Fin N) (Fin N) ℝ) k j - U ε t k j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin N, B0 * δ := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [abs_mul, abs_sub_comm]
            exact mul_le_mul (hB0.2 i k t ht) (hUε_close t ht k j).le (abs_nonneg _) hB0.1.le
        _ = (N : ℝ) * B0 * δ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hsub_c : ∀ a b : Fin N, ContinuousOn (fun t => (1 - U ε t) a b) (Icc 0 1) := fun a b =>
      ((continuousOn_const (c := (1 : Matrix (Fin N) (Fin N) ℝ) a b)).sub (hUε.1 a b)).congr
        fun t _ => (Matrix.sub_apply _ _ a b).symm
    have hmono := intervalIntegral.integral_mono_on zero_le_one
      ((continuousOn_matrix_mul hM_c hsub_c i j).abs.intervalIntegrable_of_Icc
        (μ := volume) zero_le_one)
      intervalIntegrable_const hpt
    simpa using hmono
  have hlt : (N : ℝ) * B0 * δ < |val| := by
    have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have h1 : (N : ℝ) * B0 * δ = |val| * ((N : ℝ) / (2 * ((N : ℝ) + 1))) := by
      dsimp only [δ]; field_simp [hB0.1.ne', hN1.ne']
    rw [h1]
    have hfrac : (N : ℝ) / (2 * ((N : ℝ) + 1)) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    nlinarith
  linarith

/-- **Global 3D nonlinear stationary `GL_N` scattering rigidity:** If a 1-parameter family of
parallel-transport solutions for `(ε • A, ε • Φ)` has trivial boundary scattering `U_ε(1) = 1`
and `U_ε → 1` uniformly as `ε → 0` along every boundary-to-boundary minimizing `C¹` curve in
`(B_R, g₀)`, then `Φ ≡ 0` on `Metric.closedBall 0 R`, `A = dU` on `Metric.ball 0 R`
(`U|_{S²_R} = 0`), and `curl A = 0` on `Metric.closedBall 0 R`. -/
theorem curved_herglotz_stationary_nonAbelian_rigidity_3D {N : ℕ} {n : ℝ → ℝ} {R : ℝ}
    {Φ : Fin N → Fin N → EuclideanSpace ℝ (Fin 3) → ℝ}
    {A : Fin N → Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {DA : Fin N → Fin N → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hR : 0 < R) (hH : IsC2SimpleHerglotzRadial n R)
    (hΦ : ∀ i j : Fin N, ContinuousOn (Φ i j) (Metric.closedBall 0 R))
    (hA : ∀ i j : Fin N, IsC1VectorFieldOnBall (A i j) (DA i j) R)
    (hstat : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen n c.γ c.γ' = radialBdryDist n R x y →
        ∃ U : ℝ → ℝ → Matrix (Fin N) (Fin N) ℝ,
          (∀ᶠ ε in 𝓝[≠] (0 : ℝ),
            IsParallelTransportSol n (fun i j z => ε • A i j z)
              (fun i j z => ε * Φ i j z) c (U ε) ∧ U ε 1 = 1) ∧
          (∀ δ > 0, ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1,
            ∀ i j : Fin N, |U ε t i j - (1 : Matrix (Fin N) (Fin N) ℝ) i j| < δ)) :
    (∀ i j : Fin N, ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, Φ i j x = 0) ∧
      (∃ U : EuclideanSpace ℝ (Fin 3) → Matrix (Fin N) (Fin N) ℝ,
        (∀ i j : Fin N, ContinuousOn (fun x => U x i j) (Metric.closedBall 0 R)) ∧
        (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, U x = 0) ∧
        (∀ i j : Fin N, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R,
          HasFDerivAt (fun z => U z i j) (innerSL ℝ (A i j x)) x)) ∧
      (∀ i j : Fin N, ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
        ∀ w₁ w₂ : EuclideanSpace ℝ (Fin 3),
          inner ℝ (DA i j x w₁) w₂ = inner ℝ (DA i j x w₂) w₁) := by
  refine curved_herglotz_linearized_nonAbelian_rigidity_3D hR hH hΦ hA fun x hx y hy c hmin => ?_
  obtain ⟨U, hsol, hlim⟩ := hstat x hx y hy c hmin
  have hγ_c : ContinuousOn c.γ (Icc 0 1) := fun t ht => (c.hasDeriv t ht).continuousWithinAt
  have hγ_ball : MapsTo c.γ (Icc 0 1) (Metric.closedBall 0 R) := fun t ht =>
    Metric.mem_closedBall.2 (by rw [dist_zero_right]; exact c.in_ball t ht)
  exact matrixDopplerXRay_eq_zero_of_trivial_family hH.simple.cont c
    (fun i j => (hA i j).cont_A.comp hγ_c hγ_ball)
    (fun i j => (hΦ i j).comp hγ_c hγ_ball) hsol hlim

/-- **Local outer-shell 3D nonlinear stationary `GL_N` scattering rigidity** on
`Metric.closedBall 0 R \ Metric.ball 0 r₀`. -/
theorem curved_herglotz_outerShell_stationary_nonAbelian_rigidity_3D {N : ℕ} {n : ℝ → ℝ}
    {R r₀ : ℝ} {Φ : Fin N → Fin N → EuclideanSpace ℝ (Fin 3) → ℝ}
    {A : Fin N → Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {DA : Fin N → Fin N → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hR : 0 < R) (hr₀0 : 0 < r₀) (hr₀R : r₀ < R) (hH : IsC2SimpleHerglotzRadial n R)
    (hΦ : ∀ i j : Fin N, ContinuousOn (Φ i j) (Metric.closedBall 0 R \ Metric.ball 0 r₀))
    (hA : ∀ i j : Fin N, IsC1VectorFieldOnBall (A i j) (DA i j) R)
    (hstat : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen n c.γ c.γ' = radialBdryDist n R x y →
        (∀ t ∈ Icc (0 : ℝ) 1, r₀ < ‖c.γ t‖) →
        ∃ U : ℝ → ℝ → Matrix (Fin N) (Fin N) ℝ,
          (∀ᶠ ε in 𝓝[≠] (0 : ℝ),
            IsParallelTransportSol n (fun i j z => ε • A i j z)
              (fun i j z => ε * Φ i j z) c (U ε) ∧ U ε 1 = 1) ∧
          (∀ δ > 0, ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1,
            ∀ i j : Fin N, |U ε t i j - (1 : Matrix (Fin N) (Fin N) ℝ) i j| < δ)) :
    (∀ i j : Fin N, ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.ball 0 r₀,
      Φ i j x = 0) ∧
      (∃ U : EuclideanSpace ℝ (Fin 3) → Matrix (Fin N) (Fin N) ℝ,
        (∀ i j : Fin N,
          ContinuousOn (fun x => U x i j) (Metric.closedBall 0 R \ Metric.ball 0 r₀)) ∧
        (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, U x = 0) ∧
        (∀ i j : Fin N,
          ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.closedBall 0 r₀,
            HasFDerivAt (fun z => U z i j) (innerSL ℝ (A i j x)) x)) ∧
      (∀ i j : Fin N, ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.ball 0 r₀,
        ∀ w₁ w₂ : EuclideanSpace ℝ (Fin 3),
          inner ℝ (DA i j x w₁) w₂ = inner ℝ (DA i j x w₂) w₁) := by
  refine curved_herglotz_outerShell_linearized_nonAbelian_rigidity_3D hR hr₀0 hr₀R hH hΦ hA
    fun x hx y hy c hmin hAvoid => ?_
  obtain ⟨U, hsol, hlim⟩ := hstat x hx y hy c hmin hAvoid
  have hγ_c : ContinuousOn c.γ (Icc 0 1) := fun t ht => (c.hasDeriv t ht).continuousWithinAt
  have hγ_ball : MapsTo c.γ (Icc 0 1) (Metric.closedBall 0 R) := fun t ht =>
    Metric.mem_closedBall.2 (by rw [dist_zero_right]; exact c.in_ball t ht)
  have hγ_shell : MapsTo c.γ (Icc 0 1) (Metric.closedBall 0 R \ Metric.ball 0 r₀) := fun t ht =>
    ⟨hγ_ball ht, by rw [Metric.mem_ball, dist_zero_right, not_lt]; exact (hAvoid t ht).le⟩
  exact matrixDopplerXRay_eq_zero_of_trivial_family hH.simple.cont c
    (fun i j => (hA i j).cont_A.comp hγ_c hγ_ball)
    (fun i j => (hΦ i j).comp hγ_c hγ_shell) hsol hlim

/-! ## Section 3: Polynomial Unipotent Group `U_N(ℝ)` & Truncating Picard Parallel Transport -/

/-- A real `N × N` matrix is strictly upper triangular (`𝔫_N(ℝ)`): all entries on or below the
diagonal vanish. -/
def IsStrictlyUpperTriangular {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∀ i j : Fin N, j.val ≤ i.val → M i j = 0

/-- A real `N × N` matrix is upper unitriangular / unipotent (`U_N(ℝ)`): `1`s on the diagonal and
`0`s strictly below the diagonal. -/
def IsUnipotent {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  (∀ i : Fin N, G i i = 1) ∧ (∀ i j : Fin N, j.val < i.val → G i j = 0)

/-- Exact finite-polynomial inverse for any unipotent matrix `G ∈ U_N(ℝ)`:
`unipotentInv G = ∑_{k < N} (1 - G)^k`. -/
def unipotentInv {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  ∑ k ∈ Finset.range N, (1 - G) ^ k

lemma isStrictlyUpper_pow_zero {N : ℕ} {U : Matrix (Fin N) (Fin N) ℝ}
    (hU : IsStrictlyUpperTriangular U) :
    ∀ k : ℕ, ∀ i j : Fin N, j.val < i.val + k → (U ^ k) i j = 0 := by
  intro k
  induction k with
  | zero =>
    intro i j hij; simp only [add_zero] at hij
    rw [pow_zero, Matrix.one_apply, ite_eq_right (fun h => by subst h; exact lt_irrefl _ hij)]
  | succ k ih =>
    intro i j hij
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun m _ => ?_
    by_cases hmj : j.val ≤ m.val
    · rw [hU m j hmj, mul_zero]
    · push Not at hmj
      have him : m.val < i.val + k := by omega
      rw [ih i m him, zero_mul]

lemma isStrictlyUpper_pow_N {N : ℕ} {U : Matrix (Fin N) (Fin N) ℝ}
    (hU : IsStrictlyUpperTriangular U) : U ^ N = 0 := by
  ext i j
  rw [Matrix.zero_apply]
  exact isStrictlyUpper_pow_zero hU N i j (by omega)

lemma isUnipotent_one {N : ℕ} : IsUnipotent (1 : Matrix (Fin N) (Fin N) ℝ) :=
  ⟨fun i => by simp, fun i j hij => by
    rw [Matrix.one_apply, ite_eq_right (fun h => by subst h; exact lt_irrefl _ hij)]⟩

lemma isUnipotent_mul {N : ℕ} {G₁ G₂ : Matrix (Fin N) (Fin N) ℝ}
    (h₁ : IsUnipotent G₁) (h₂ : IsUnipotent G₂) : IsUnipotent (G₁ * G₂) := by
  constructor
  · intro i
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [h₁.1 i, h₂.1 i, mul_one]
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with hlt | hgt
      · rw [h₁.2 i k hlt, zero_mul]
      · rw [h₂.2 k i hgt, mul_zero]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  · intro i j hij
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hki : k.val < i.val
    · rw [h₁.2 i k hki, zero_mul]
    · push Not at hki
      rw [h₂.2 k j (by omega), mul_zero]

lemma isUnipotent_one_sub_strictUpper {N : ℕ} {G : Matrix (Fin N) (Fin N) ℝ}
    (hG : IsUnipotent G) : IsStrictlyUpperTriangular (1 - G) := by
  intro i j hij
  rw [Matrix.sub_apply]
  rcases eq_or_lt_of_le hij with heq | hlt
  · have : i = j := Fin.ext heq.symm
    subst this; rw [Matrix.one_apply_eq, hG.1, sub_self]
  · rw [Matrix.one_apply, ite_eq_right (fun h => by subst h; exact lt_irrefl _ hlt), hG.2 i j hlt,
      sub_zero]

theorem unipotentInv_mul {N : ℕ} {G : Matrix (Fin N) (Fin N) ℝ} (hG : IsUnipotent G) :
    unipotentInv G * G = 1 := by
  let U : Matrix (Fin N) (Fin N) ℝ := 1 - G
  have hG_eq : G = 1 - U := by dsimp only [U]; abel
  have hU_nil : U ^ N = 0 := isStrictlyUpper_pow_N (isUnipotent_one_sub_strictUpper hG)
  have hgeom : ∀ m : ℕ, (∑ k ∈ Finset.range m, U ^ k) * (1 - U) = 1 - U ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, add_mul, ih, mul_sub, mul_one, ← pow_succ]
      abel
  change (∑ k ∈ Finset.range N, U ^ k) * G = 1
  rw [hG_eq, hgeom N, hU_nil, sub_zero]

theorem mul_unipotentInv {N : ℕ} {G : Matrix (Fin N) (Fin N) ℝ} (hG : IsUnipotent G) :
    G * unipotentInv G = 1 := by
  let U : Matrix (Fin N) (Fin N) ℝ := 1 - G
  have hG_eq : G = 1 - U := by dsimp only [U]; abel
  have hU_nil : U ^ N = 0 := isStrictlyUpper_pow_N (isUnipotent_one_sub_strictUpper hG)
  have hgeom : ∀ m : ℕ, (1 - U) * (∑ k ∈ Finset.range m, U ^ k) = 1 - U ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']
      abel
  change G * (∑ k ∈ Finset.range N, U ^ k) = 1
  rw [hG_eq, hgeom N, hU_nil, sub_zero]

theorem unipotentInv_isUnipotent {N : ℕ} {G : Matrix (Fin N) (Fin N) ℝ} (hG : IsUnipotent G) :
    IsUnipotent (unipotentInv G) := by
  have hU := isUnipotent_one_sub_strictUpper hG
  constructor
  · intro i
    dsimp only [unipotentInv]
    rw [Matrix.sum_apply]
    have hNpos : 0 < N := lt_of_le_of_lt (Nat.zero_le _) i.isLt
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk0
      exact isStrictlyUpper_pow_zero hU k i i (by omega)
    · intro h0; exact (h0 (Finset.mem_range.2 hNpos)).elim
  · intro i j hij
    dsimp only [unipotentInv]
    rw [Matrix.sum_apply]
    refine Finset.sum_eq_zero fun k _ => isStrictlyUpper_pow_zero hU k i j (by omega)

theorem unipotentInv_one {N : ℕ} : unipotentInv (1 : Matrix (Fin N) (Fin N) ℝ) = 1 := by
  have h := mul_unipotentInv (isUnipotent_one (N := N))
  simpa using h

omit [CompleteSpace V] in
/-- Structural Picard iteration for strictly upper-triangular matrix parallel transport along `c`:
`P_0(t) = 1`, `P_{k+1}(t) = 1 - ∫₀^t M(s) * P_k(s) ds`. Truncates identically at `k = N`! -/
def unipotentPicard {N : ℕ} (n : ℝ → ℝ) (A : Fin N → Fin N → V → V)
    (Φ : Fin N → Fin N → V → ℝ) {R : ℝ} {x y : V} (c : AdmissibleRadialCurve R x y) :
    ℕ → ℝ → Matrix (Fin N) (Fin N) ℝ
  | 0, _ => 1
  | k + 1, t =>
      Matrix.of fun i j =>
        (1 : Matrix (Fin N) (Fin N) ℝ) i j -
          ∫ s in (0 : ℝ)..t, (connHiggsMatrix n A Φ c.γ c.γ' s * unipotentPicard n A Φ c k s) i j

omit [CompleteSpace V] in
/-- Exact unique finite-amplitude unipotent parallel-transport fundamental matrix `U(t) ∈ U_N(ℝ)`
along `c` for any strictly upper-triangular `(A, Φ)`. -/
def unipotentParallelTransport {N : ℕ} (n : ℝ → ℝ) (A : Fin N → Fin N → V → V)
    (Φ : Fin N → Fin N → V → ℝ) {R : ℝ} {x y : V} (c : AdmissibleRadialCurve R x y)
    (t : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  unipotentPicard n A Φ c N t

omit [CompleteSpace V] in
private lemma unipotentPicard_cont {N : ℕ} {n : ℝ → ℝ} {R : ℝ} {x y : V}
    {A : Fin N → Fin N → V → V} {Φ : Fin N → Fin N → V → ℝ}
    {c : AdmissibleRadialCurve R x y}
    (hM_c : ∀ i j : Fin N, ContinuousOn (fun t => connHiggsMatrix n A Φ c.γ c.γ' t i j)
      (Icc 0 1)) :
    ∀ k : ℕ, ∀ i j : Fin N, ContinuousOn (fun t => unipotentPicard n A Φ c k t i j) (Icc 0 1) := by
  intro k
  induction k with
  | zero => intro i j; exact continuousOn_const
  | succ k ih =>
    intro i j
    have hprod_c : ContinuousOn
        (fun s => (connHiggsMatrix n A Φ c.γ c.γ' s * unipotentPicard n A Φ c k s) i j)
        (Icc 0 1) := continuousOn_matrix_mul hM_c ih i j
    have hint : IntervalIntegrable
        (fun s => (connHiggsMatrix n A Φ c.γ c.γ' s * unipotentPicard n A Φ c k s) i j)
        volume 0 1 := hprod_c.intervalIntegrable_of_Icc (μ := volume) zero_le_one
    have hprim := intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
    rw [uIcc_of_le zero_le_one] at hprim
    exact (continuousOn_const.sub hprim).congr fun t _ => rfl

omit [CompleteSpace V] in
private lemma unipotentPicard_isUnipotent {N : ℕ} {n : ℝ → ℝ} {R : ℝ} {x y : V}
    {A : Fin N → Fin N → V → V} {Φ : Fin N → Fin N → V → ℝ}
    {c : AdmissibleRadialCurve R x y}
    (hM_u : ∀ t ∈ Icc (0 : ℝ) 1, IsStrictlyUpperTriangular (connHiggsMatrix n A Φ c.γ c.γ' t)) :
    ∀ k : ℕ, ∀ t ∈ Icc (0 : ℝ) 1, IsUnipotent (unipotentPicard n A Φ c k t) := by
  intro k
  induction k with
  | zero => intro _ _; exact isUnipotent_one
  | succ k ih =>
    intro t ht
    have hprod0 : ∀ i j : Fin N, j.val ≤ i.val → ∀ s ∈ uIcc (0 : ℝ) t,
        (connHiggsMatrix n A Φ c.γ c.γ' s * unipotentPicard n A Φ c k s) i j = 0 := by
      intro i j hij s hs
      rw [uIcc_of_le ht.1] at hs
      have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun m _ => ?_
      by_cases hmi : m.val ≤ i.val
      · rw [hM_u s hsI i m hmi, zero_mul]
      · push Not at hmi
        rw [(ih s hsI).2 m j (by omega), mul_zero]
    constructor
    · intro i
      simp only [unipotentPicard, Matrix.of_apply, Matrix.one_apply_eq]
      have h0 : ∫ s in (0 : ℝ)..t,
          (connHiggsMatrix n A Φ c.γ c.γ' s * unipotentPicard n A Φ c k s) i i =
          ∫ _ in (0 : ℝ)..t, (0 : ℝ) :=
        intervalIntegral.integral_congr fun s hs => hprod0 i i le_rfl s hs
      rw [h0, intervalIntegral.integral_zero, sub_zero]
    · intro i j hij
      simp only [unipotentPicard, Matrix.of_apply]
      rw [Matrix.one_apply, ite_eq_right (fun h => by subst h; exact lt_irrefl _ hij)]
      have h0 : ∫ s in (0 : ℝ)..t,
          (connHiggsMatrix n A Φ c.γ c.γ' s * unipotentPicard n A Φ c k s) i j =
          ∫ _ in (0 : ℝ)..t, (0 : ℝ) :=
        intervalIntegral.integral_congr fun s hs => hprod0 i j hij.le s hs
      rw [h0, intervalIntegral.integral_zero, sub_zero]

omit [CompleteSpace V] in
private lemma unipotentPicard_diff_zero {N : ℕ} {n : ℝ → ℝ} {R : ℝ} {x y : V}
    {A : Fin N → Fin N → V → V} {Φ : Fin N → Fin N → V → ℝ}
    {c : AdmissibleRadialCurve R x y}
    (hM_u : ∀ t ∈ Icc (0 : ℝ) 1, IsStrictlyUpperTriangular (connHiggsMatrix n A Φ c.γ c.γ' t)) :
    ∀ k : ℕ, ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j : Fin N, j.val < i.val + k + 1 →
      unipotentPicard n A Φ c (k + 1) t i j = unipotentPicard n A Φ c k t i j := by
  intro k
  induction k with
  | zero =>
    intro t ht i j hij
    have hij' : j.val ≤ i.val := by omega
    have hu0 := unipotentPicard_isUnipotent hM_u 0 t ht
    have hu1 := unipotentPicard_isUnipotent hM_u 1 t ht
    rcases eq_or_lt_of_le hij' with heq | hlt
    · have : i = j := Fin.ext heq.symm; subst this; rw [hu1.1, hu0.1]
    · rw [hu1.2 i j hlt, hu0.2 i j hlt]
  | succ k ih =>
    intro t ht i j hij
    conv_lhs => rw [unipotentPicard]
    conv_rhs => rw [unipotentPicard]
    simp only [Matrix.of_apply]
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht.1] at hs
    have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
    simp only [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hmi : m.val ≤ i.val
    · rw [hM_u s hsI i m hmi, zero_mul, zero_mul]
    · push Not at hmi
      rw [ih s hsI m j (by omega)]

omit [CompleteSpace V] in
/-- **Exact unconditional existence of the finite-amplitude unipotent parallel-transport solution**
`unipotentParallelTransport n A Φ c` (ZERO smallness, ZERO Picard–Lindelöf!). -/
theorem unipotentParallelTransport_isSol {N : ℕ} {n : ℝ → ℝ} {R : ℝ} {x y : V}
    {A : Fin N → Fin N → V → V} {Φ : Fin N → Fin N → V → ℝ}
    {c : AdmissibleRadialCurve R x y}
    (hM_c : ∀ i j : Fin N, ContinuousOn (fun t => connHiggsMatrix n A Φ c.γ c.γ' t i j)
      (Icc 0 1))
    (hM_u : ∀ t ∈ Icc (0 : ℝ) 1, IsStrictlyUpperTriangular (connHiggsMatrix n A Φ c.γ c.γ' t)) :
    IsParallelTransportSol n A Φ c (unipotentParallelTransport n A Φ c) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, IsUnipotent (unipotentParallelTransport n A Φ c t)) := by
  have hfix : ∀ t ∈ Icc (0 : ℝ) 1,
      unipotentPicard n A Φ c (N + 1) t = unipotentPicard n A Φ c N t := fun t ht => by
    ext i j; exact unipotentPicard_diff_zero hM_u N t ht i j (by omega)
  refine ⟨⟨unipotentPicard_cont hM_c N, ?_, ?_⟩, unipotentPicard_isUnipotent hM_u N⟩
  · intro i j t ht
    have hprod_c : ContinuousOn
        (fun s => (connHiggsMatrix n A Φ c.γ c.γ' s * unipotentPicard n A Φ c N s) i j)
        (Icc 0 1) := continuousOn_matrix_mul hM_c (unipotentPicard_cont hM_c N) i j
    have hint : IntervalIntegrable
        (fun s => (connHiggsMatrix n A Φ c.γ c.γ' s * unipotentPicard n A Φ c N s) i j)
        volume 0 t :=
      (hprod_c.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc (μ := volume) ht.1.le
    have hsm : StronglyMeasurableAtFilter
        (fun s => (connHiggsMatrix n A Φ c.γ c.γ' s * unipotentPicard n A Φ c N s) i j)
        (𝓝 t) volume :=
      (hprod_c.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht
    have hca : ContinuousAt
        (fun s => (connHiggsMatrix n A Φ c.γ c.γ' s * unipotentPicard n A Φ c N s) i j) t :=
      hprod_c.continuousAt (Icc_mem_nhds ht.1 ht.2)
    have hd_int := intervalIntegral.integral_hasDerivAt_right hint hsm hca
    have hd_sub := (hasDerivAt_const t ((1 : Matrix (Fin N) (Fin N) ℝ) i j)).sub hd_int
    rw [zero_sub] at hd_sub
    refine hd_sub.congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    exact (congr_fun (congr_fun (hfix s hs) i) j).symm
  · dsimp only [unipotentParallelTransport]
    rw [← hfix 0 ⟨le_rfl, zero_le_one⟩]
    ext i j
    simp [unipotentPicard]

omit [CompleteSpace V] in
/-- **Exact uniqueness of strictly upper-triangular parallel transport** on `[0, 1]` (by downward
row induction using Lagrange MVT — zero Gronwall inequality needed!). -/
theorem unipotentParallelTransport_unique {N : ℕ} {n : ℝ → ℝ} {R : ℝ} {x y : V}
    {A : Fin N → Fin N → V → V} {Φ : Fin N → Fin N → V → ℝ}
    {c : AdmissibleRadialCurve R x y}
    (hM_u : ∀ t ∈ Icc (0 : ℝ) 1, IsStrictlyUpperTriangular (connHiggsMatrix n A Φ c.γ c.γ' t))
    {U₁ U₂ : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (h₁ : IsParallelTransportSol n A Φ c U₁) (h₂ : IsParallelTransportSol n A Φ c U₂)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : U₁ t = U₂ t := by
  have hrow : ∀ d : ℕ, ∀ i j : Fin N, N ≤ i.val + d → ∀ s ∈ Icc (0 : ℝ) 1,
      U₁ s i j = U₂ s i j := by
    intro d
    induction d with
    | zero => intro i _ hi; omega
    | succ d ih =>
      intro i j hi s hs
      have hdiff_c : ContinuousOn (fun r => U₁ r i j - U₂ r i j) (Icc 0 1) :=
        (h₁.1 i j).sub (h₂.1 i j)
      have hdiff_d : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun z => U₁ z i j - U₂ z i j) 0 r := by
        intro r hr
        have hsub := (h₁.2.1 i j r hr).sub (h₂.2.1 i j r hr)
        refine hsub.congr_deriv ?_
        have hsum : (connHiggsMatrix n A Φ c.γ c.γ' r * U₁ r) i j =
            (connHiggsMatrix n A Φ c.γ c.γ' r * U₂ r) i j := by
          simp only [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hki : k.val ≤ i.val
          · rw [hM_u r (Ioo_subset_Icc_self hr) i k hki, zero_mul, zero_mul]
          · push Not at hki
            rw [ih k j (by omega) r (Ioo_subset_Icc_self hr)]
        rw [hsum]; ring
      have h0 : U₁ 0 i j - U₂ 0 i j = 0 := by rw [h₁.2.2, h₂.2.2, sub_self]
      rcases eq_or_lt_of_le hs.1 with rfl | hs0
      · exact sub_eq_zero.1 h0
      · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun z => U₁ z i j - U₂ z i j)
          (fun _ => 0) hs0 (hdiff_c.mono (Icc_subset_Icc_right hs.2))
          (fun r hr => hdiff_d r ⟨hr.1, hr.2.trans_le hs.2⟩)
        rw [h0, sub_zero, sub_zero, eq_comm, div_eq_zero_iff] at hslope
        exact sub_eq_zero.1 (hslope.resolve_right hs0.ne')
  ext i j
  exact hrow N i j (by omega) t ht

/-! ## Section 4: `C¹` Unipotent Gauge Calculus & Finite-Amplitude Nonlinear Rigidity in 3D -/

omit [CompleteSpace V] in
/-- Upgrade a potential continuous on `Metric.closedBall 0 R` with continuous gradient `A` on
`Metric.closedBall 0 R` and `HasFDerivAt v (innerSL ℝ (A x)) x` on `Metric.ball 0 R` to
`HasFDerivWithinAt v (innerSL ℝ (A x)) (Metric.closedBall 0 R) x` EVERYWHERE on `closedBall 0 R`
(including `S²_R`), by strict convexity of the Euclidean norm + Lagrange MVT! -/
private lemma hasFDerivWithinAt_closedBall_of_ball {R : ℝ} {v : V → ℝ} {A : V → V}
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
    have hpos : 0 < t * (1 - t) * ‖y - x‖ ^ 2 := by
      have hne : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hyx)
      have h1t : 0 < 1 - t := sub_pos.2 ht.2
      exact mul_pos (mul_pos ht.1 h1t) (sq_pos_of_pos hne)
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
/-- Strictly upper-triangular matrix connection + Higgs field on `S ⊆ V`. -/
def IsStrictlyUpperTriangularField {N : ℕ} (A : Fin N → Fin N → V → V)
    (Φ : Fin N → Fin N → V → ℝ) (S : Set V) : Prop :=
  ∀ x ∈ S, ∀ i j : Fin N, j.val ≤ i.val → A i j x = 0 ∧ Φ i j x = 0

omit [CompleteSpace V] in
/-- A `C¹` unipotent gauge transformation `G : V → U_N(ℝ)` on `Metric.closedBall 0 R` with
`G|_{S²_R} = 1` and `C¹` gradient `gradG` (automatically preserving `IsC1VectorFieldOnBall`!). -/
structure IsC1UnipotentGaugeOnBall {N : ℕ} (G : V → Matrix (Fin N) (Fin N) ℝ)
    (gradG : Fin N → Fin N → V → V) (DgradG : Fin N → Fin N → V → V →L[ℝ] V) (R : ℝ) : Prop where
  unipotent : ∀ x ∈ Metric.closedBall (0 : V) R, IsUnipotent (G x)
  bdry : ∀ x ∈ Metric.sphere (0 : V) R, G x = 1
  cont_G : ∀ i j : Fin N, ContinuousOn (fun x => G x i j) (Metric.closedBall 0 R)
  hasFDeriv_G : ∀ i j : Fin N, ∀ x ∈ Metric.closedBall (0 : V) R,
    HasFDerivWithinAt (fun z => G z i j) (innerSL ℝ (gradG i j x)) (Metric.closedBall 0 R) x
  c1_gradG : ∀ i j : Fin N, IsC1VectorFieldOnBall (gradG i j) (DgradG i j) R
  strictUpper_gradG : ∀ x ∈ Metric.closedBall (0 : V) R,
    ∀ i j : Fin N, j.val ≤ i.val → gradG i j x = 0

omit [CompleteSpace V] in
/-- Product of a `C¹` scalar field (with `C¹` gradient) and a `C¹` vector field is `C¹`. -/
private lemma isC1VectorField_smul {R : ℝ} {f : V → ℝ} {gradf : V → V} {A : V → V}
    {DA : V → V →L[ℝ] V}
    (hf_c : ContinuousOn f (Metric.closedBall 0 R))
    (hgradf_c : ContinuousOn gradf (Metric.closedBall 0 R))
    (hf_d : ∀ x ∈ Metric.closedBall (0 : V) R,
      HasFDerivWithinAt f (innerSL ℝ (gradf x)) (Metric.closedBall 0 R) x)
    (hA : IsC1VectorFieldOnBall A DA R) :
    ∃ D : V → V →L[ℝ] V, IsC1VectorFieldOnBall (fun x => f x • A x) D R := by
  refine ⟨fun x => f x • DA x + (innerSL ℝ (gradf x)).smulRight (A x), ?_, ?_, ?_⟩
  · intro x hx
    exact (hf_d x hx).fun_smul (hA.hasFDeriv x hx)
  · exact hf_c.smul hA.cont_A
  · refine (hf_c.smul hA.cont_DA).add ?_
    exact ((ContinuousLinearMap.smulRightL ℝ V V).continuous.comp_continuousOn
      ((innerSL ℝ (E := V)).continuous.comp_continuousOn hgradf_c)).clm_apply hA.cont_A

omit [CompleteSpace V] in
/-- Finite sum of `C¹` vector fields on `Metric.closedBall 0 R` is `C¹`. -/
private lemma isC1VectorField_sum {ι : Type*} {R : ℝ} (s : Finset ι) {f : ι → V → V}
    (hf : ∀ k ∈ s, ∃ Df : V → V →L[ℝ] V, IsC1VectorFieldOnBall (f k) Df R) :
    ∃ D : V → V →L[ℝ] V, IsC1VectorFieldOnBall (fun x => ∑ k ∈ s, f k x) D R := by
  classical
  choose Df hDf using fun k (hk : k ∈ s) => hf k hk
  let Df' : ι → V → V →L[ℝ] V := fun k => if hk : k ∈ s then Df k hk else 0
  refine ⟨fun x => ∑ k ∈ s, Df' k x, ?_, ?_, ?_⟩
  · intro x hx
    exact HasFDerivWithinAt.fun_sum (u := s) (A := fun k z => f k z)
      (A' := fun k => Df' k x) fun k hk => by
        dsimp only [Df']; rw [dite_eq_left hk]; exact (hDf k hk).hasFDeriv x hx
  · exact continuousOn_finsetSum s fun k hk => (hDf k hk).cont_A
  · exact continuousOn_finsetSum s fun k hk => by
      dsimp only [Df']; rw [dite_eq_left hk]; exact (hDf k hk).cont_DA

omit [CompleteSpace V] in
/-- Identity unipotent gauge `G ≡ 1` is `IsC1UnipotentGaugeOnBall`. -/
private lemma isC1UnipotentGauge_one {N : ℕ} {R : ℝ} :
    IsC1UnipotentGaugeOnBall (V := V) (N := N) (fun _ => 1) (fun _ _ _ => 0)
      (fun _ _ _ => 0) R where
  unipotent _ _ := isUnipotent_one
  bdry _ _ := rfl
  cont_G _ _ := continuousOn_const
  hasFDeriv_G i j x _ := by
    have h := hasFDerivWithinAt_const (𝕜 := ℝ) ((1 : Matrix (Fin N) (Fin N) ℝ) i j) x
      (Metric.closedBall 0 R)
    simpa only [map_zero] using h
  c1_gradG _ _ := ⟨fun x _ => hasFDerivWithinAt_const (𝕜 := ℝ) (0 : V) x _,
    continuousOn_const, continuousOn_const⟩
  strictUpper_gradG _ _ _ _ _ := rfl

omit [CompleteSpace V] in
/-- Product of two `C¹` unipotent gauges `G * H` is a `C¹` unipotent gauge! -/
private lemma isC1UnipotentGauge_mul {N : ℕ} {R : ℝ}
    {G H : V → Matrix (Fin N) (Fin N) ℝ}
    {gradG gradH : Fin N → Fin N → V → V}
    {DgradG DgradH : Fin N → Fin N → V → V →L[ℝ] V}
    (hG : IsC1UnipotentGaugeOnBall G gradG DgradG R)
    (hH : IsC1UnipotentGaugeOnBall H gradH DgradH R) :
    ∃ DgradGH : Fin N → Fin N → V → V →L[ℝ] V,
      IsC1UnipotentGaugeOnBall (fun x => G x * H x)
        (fun i j x => ∑ k : Fin N, (G x i k • gradH k j x + H x k j • gradG i k x))
        DgradGH R := by
  have hc1 : ∀ i j : Fin N, ∃ D,
      IsC1VectorFieldOnBall
        (fun x => ∑ k : Fin N, (G x i k • gradH k j x + H x k j • gradG i k x)) D R := by
    intro i j
    refine isC1VectorField_sum Finset.univ fun k _ => ?_
    obtain ⟨D1, hD1⟩ := isC1VectorField_smul (hG.cont_G i k) (hG.c1_gradG i k).cont_A
      (hG.hasFDeriv_G i k) (hH.c1_gradG k j)
    obtain ⟨D2, hD2⟩ := isC1VectorField_smul (hH.cont_G k j) (hH.c1_gradG k j).cont_A
      (hH.hasFDeriv_G k j) (hG.c1_gradG i k)
    exact ⟨fun x => D1 x + D2 x, fun x hx => (hD1.hasFDeriv x hx).fun_add (hD2.hasFDeriv x hx),
      hD1.cont_A.add hD2.cont_A, hD1.cont_DA.add hD2.cont_DA⟩
  choose DgradGH hDgradGH using hc1
  refine ⟨DgradGH, ?_, ?_, ?_, ?_, hDgradGH, ?_⟩
  · intro x hx; exact isUnipotent_mul (hG.unipotent x hx) (hH.unipotent x hx)
  · intro x hx; rw [hG.bdry x hx, hH.bdry x hx, Matrix.mul_one]
  · intro i j
    exact (continuousOn_finsetSum Finset.univ fun k _ =>
      (hG.cont_G i k).mul (hH.cont_G k j)).congr fun x _ => by simp [Matrix.mul_apply]
  · intro i j x hx
    have hsum := HasFDerivWithinAt.fun_sum (u := Finset.univ)
      (A := fun (k : Fin N) z => G z i k * H z k j)
      (A' := fun k : Fin N => innerSL ℝ (G x i k • gradH k j x + H x k j • gradG i k x))
      fun k _ => by
        have hm := (hG.hasFDeriv_G i k x hx).fun_mul (hH.hasFDeriv_G k j x hx)
        convert hm using 1
        ext w; simp [innerSL_apply_apply]
    have heq : (fun z => (G z * H z) i j) = fun z => ∑ k : Fin N, G z i k * H z k j := by
      funext z; simp [Matrix.mul_apply]
    rw [heq]
    convert hsum using 1
    ext w; simp [innerSL_apply_apply]
  · intro x hx i j hij
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hki : k.val < i.val
    · rw [(hG.unipotent x hx).2 i k hki, zero_smul, zero_add,
        hG.strictUpper_gradG x hx i k hki.le, smul_zero]
    · push Not at hki
      by_cases hjk : j.val ≤ k.val
      · rw [hH.strictUpper_gradG x hx k j hjk, smul_zero, zero_add]
        rcases eq_or_lt_of_le hjk with heq | hlt
        · rw [hG.strictUpper_gradG x hx i k (by omega), smul_zero]
        · rw [(hH.unipotent x hx).2 k j hlt, zero_smul]
      · omega

omit [CompleteSpace V] in
/-- Polynomial inverse `unipotentInv ∘ G` of a `C¹` unipotent gauge is `C¹` with explicit gradient
`gradGinv`! -/
private lemma isC1UnipotentGauge_inv {N : ℕ} {R : ℝ}
    {G : V → Matrix (Fin N) (Fin N) ℝ} {gradG : Fin N → Fin N → V → V}
    {DgradG : Fin N → Fin N → V → V →L[ℝ] V}
    (hG : IsC1UnipotentGaugeOnBall G gradG DgradG R) :
    ∃ gradGinv : Fin N → Fin N → V → V,
      (∀ i j : Fin N, ContinuousOn (fun x => unipotentInv (G x) i j) (Metric.closedBall 0 R)) ∧
      (∀ i j : Fin N, ContinuousOn (gradGinv i j) (Metric.closedBall 0 R)) ∧
      (∀ i j : Fin N, ∀ x ∈ Metric.closedBall (0 : V) R,
        HasFDerivWithinAt (fun z => unipotentInv (G z) i j)
          (innerSL ℝ (gradGinv i j x)) (Metric.closedBall 0 R) x) := by
  let U : V → Matrix (Fin N) (Fin N) ℝ := fun x => 1 - G x
  have hpow : ∀ k : ℕ, ∃ g : Fin N → Fin N → V → V,
      (∀ i j : Fin N, ContinuousOn (fun x => (U x ^ k) i j) (Metric.closedBall 0 R)) ∧
      (∀ i j : Fin N, ContinuousOn (g i j) (Metric.closedBall 0 R)) ∧
      (∀ i j : Fin N, ∀ x ∈ Metric.closedBall (0 : V) R,
        HasFDerivWithinAt (fun z => (U z ^ k) i j) (innerSL ℝ (g i j x))
          (Metric.closedBall 0 R) x) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun _ _ _ => 0, fun _ _ => continuousOn_const, fun _ _ => continuousOn_const,
        fun i j x _ => ?_⟩
      simpa only [pow_zero, map_zero] using
        hasFDerivWithinAt_const (𝕜 := ℝ) ((1 : Matrix (Fin N) (Fin N) ℝ) i j) x
          (Metric.closedBall 0 R)
    | succ k ih =>
      obtain ⟨gk, hkc, hgkc, hkd⟩ := ih
      refine ⟨fun i j x => ∑ m : Fin N, ((U x ^ k) i m • (-gradG m j x) + U x m j • gk i m x),
        ?_, ?_, ?_⟩
      · intro i j
        have hUc : ∀ a b : Fin N, ContinuousOn (fun x => U x a b) (Metric.closedBall 0 R) :=
          fun a b => continuousOn_const.sub (hG.cont_G a b)
        exact (continuousOn_finsetSum Finset.univ fun m _ =>
          (hkc i m).mul (hUc m j)).congr fun x _ => by simp [pow_succ, Matrix.mul_apply]
      · intro i j
        have hUc : ∀ a b : Fin N, ContinuousOn (fun x => U x a b) (Metric.closedBall 0 R) :=
          fun a b => continuousOn_const.sub (hG.cont_G a b)
        exact continuousOn_finsetSum Finset.univ fun m _ =>
          ((hkc i m).smul (hG.c1_gradG m j).cont_A.neg).add ((hUc m j).smul (hgkc i m))
      · intro i j x hx
        have hUd : ∀ a b : Fin N, HasFDerivWithinAt (fun z => U z a b)
            (innerSL ℝ (-gradG a b x)) (Metric.closedBall 0 R) x := fun a b => by
          have h1 := (hasFDerivWithinAt_const (𝕜 := ℝ) ((1 : Matrix (Fin N) (Fin N) ℝ) a b) x
            (Metric.closedBall 0 R)).fun_sub (hG.hasFDeriv_G a b x hx)
          have hfeq : (fun z => U z a b) = fun z => (1 : Matrix (Fin N) (Fin N) ℝ) a b - G z a b :=
            rfl
          rw [hfeq]; convert h1 using 1; ext w; simp [innerSL_apply_apply]
        have hsum := HasFDerivWithinAt.fun_sum (u := Finset.univ)
          (A := fun (m : Fin N) z => (U z ^ k) i m * U z m j)
          (A' := fun m : Fin N =>
            innerSL ℝ ((U x ^ k) i m • (-gradG m j x) + U x m j • gk i m x))
          fun m _ => by
            have hm := (hkd i m x hx).fun_mul (hUd m j)
            convert hm using 1
            ext w; simp [innerSL_apply_apply]
        have heq : (fun z => (U z ^ (k + 1)) i j) =
            fun z => ∑ m : Fin N, (U z ^ k) i m * U z m j := by
          funext z; simp [pow_succ, Matrix.mul_apply]
        rw [heq]
        convert hsum using 1
        ext w; simp [innerSL_apply_apply]
  choose gk hkc hgkc hkd using hpow
  refine ⟨fun i j x => ∑ k ∈ Finset.range N, gk k i j x, ?_, ?_, ?_⟩
  · intro i j
    exact (continuousOn_finsetSum (Finset.range N) fun k _ => hkc k i j).congr fun x _ => by
      simp [unipotentInv, U, Matrix.sum_apply]
  · intro i j
    exact continuousOn_finsetSum (Finset.range N) fun k _ => hgkc k i j
  · intro i j x hx
    have hsum := HasFDerivWithinAt.fun_sum (u := Finset.range N)
      (A := fun k z => (U z ^ k) i j) (A' := fun k => innerSL ℝ (gk k i j x))
      fun k _ => hkd k i j x hx
    have heq : (fun z => unipotentInv (G z) i j) =
        fun z => ∑ k ∈ Finset.range N, (U z ^ k) i j := by
      funext z; simp [unipotentInv, U, Matrix.sum_apply]
    rw [heq]
    convert hsum using 1
    ext w; simp [innerSL_apply_apply]

omit [CompleteSpace V] in
/-- A `C¹` unipotent gauge transformation preserves `IsC1VectorFieldOnBall`, `ContinuousOn` Higgs,
strict upper-triangularity, AND leaves `unipotentParallelTransport n A Φ c 1` strictly invariant! -/
private lemma unipotent_gauge_preserves_and_invariance {N : ℕ} {n : ℝ → ℝ} {R : ℝ}
    {A : Fin N → Fin N → V → V} {DA : Fin N → Fin N → V → V →L[ℝ] V}
    {Φ : Fin N → Fin N → V → ℝ}
    {G : V → Matrix (Fin N) (Fin N) ℝ} {gradG : Fin N → Fin N → V → V}
    {DgradG : Fin N → Fin N → V → V →L[ℝ] V}
    (hn : ContinuousOn n (Icc 0 R))
    (hA : ∀ i j : Fin N, IsC1VectorFieldOnBall (A i j) (DA i j) R)
    (hΦ : ∀ i j : Fin N, ContinuousOn (Φ i j) (Metric.closedBall 0 R))
    (hsu : IsStrictlyUpperTriangularField A Φ (Metric.closedBall 0 R))
    (hG : IsC1UnipotentGaugeOnBall G gradG DgradG R) :
    (∀ i j : Fin N, ∃ DA',
      IsC1VectorFieldOnBall (gaugeTransformConn G (fun x => unipotentInv (G x)) gradG A i j)
        DA' R) ∧
      (∀ i j : Fin N, ContinuousOn
        (gaugeTransformHiggs G (fun x => unipotentInv (G x)) Φ i j) (Metric.closedBall 0 R)) ∧
      IsStrictlyUpperTriangularField
        (gaugeTransformConn G (fun x => unipotentInv (G x)) gradG A)
        (gaugeTransformHiggs G (fun x => unipotentInv (G x)) Φ) (Metric.closedBall 0 R) ∧
      (∀ x ∈ Metric.sphere (0 : V) R, ∀ y ∈ Metric.sphere (0 : V) R,
        ∀ c : AdmissibleRadialCurve R x y,
          unipotentParallelTransport n
            (gaugeTransformConn G (fun x => unipotentInv (G x)) gradG A)
            (gaugeTransformHiggs G (fun x => unipotentInv (G x)) Φ) c 1 =
          unipotentParallelTransport n A Φ c 1) := by
  let Ginv : V → Matrix (Fin N) (Fin N) ℝ := fun x => unipotentInv (G x)
  let A' := gaugeTransformConn G Ginv gradG A
  let Φ' := gaugeTransformHiggs G Ginv Φ
  obtain ⟨gradGinv, hGinv_c, hgradGinv_c, hGinv_d⟩ := isC1UnipotentGauge_inv hG
  have hA'_c1 : ∀ i j : Fin N, ∃ DA', IsC1VectorFieldOnBall (A' i j) DA' R := by
    intro i j
    refine isC1VectorField_sum Finset.univ fun k _ => ?_
    obtain ⟨Ds, hDs⟩ := isC1VectorField_sum Finset.univ (f := fun l x => G x l j • A k l x)
      fun l _ => isC1VectorField_smul (hG.cont_G l j) (hG.c1_gradG l j).cont_A
        (hG.hasFDeriv_G l j) (hA k l)
    have hinner : IsC1VectorFieldOnBall (fun x => gradG k j x + ∑ l : Fin N, G x l j • A k l x)
        (fun x => DgradG k j x + Ds x) R :=
      ⟨fun x hx => ((hG.c1_gradG k j).hasFDeriv x hx).fun_add (hDs.hasFDeriv x hx),
        (hG.c1_gradG k j).cont_A.add hDs.cont_A, (hG.c1_gradG k j).cont_DA.add hDs.cont_DA⟩
    exact isC1VectorField_smul (hGinv_c i k) (hgradGinv_c i k) (hGinv_d i k) hinner
  have hΦ'_c : ∀ i j : Fin N, ContinuousOn (Φ' i j) (Metric.closedBall 0 R) := fun i j =>
    continuousOn_finsetSum Finset.univ fun k _ =>
      continuousOn_finsetSum Finset.univ fun l _ =>
        ((hGinv_c i k).mul (hΦ k l)).mul (hG.cont_G l j)
  have hsu' : IsStrictlyUpperTriangularField A' Φ' (Metric.closedBall 0 R) := by
    intro x hx i j hij
    have hGi := hG.unipotent x hx
    have hGi_inv := unipotentInv_isUnipotent hGi
    constructor
    · dsimp only [A', Ginv, gaugeTransformConn]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hki : k.val < i.val
      · rw [hGi_inv.2 i k hki, zero_smul]
      · push Not at hki
        rw [hG.strictUpper_gradG x hx k j (by omega), zero_add]
        have hs0 : ∑ l : Fin N, G x l j • A k l x = 0 := by
          refine Finset.sum_eq_zero fun l _ => ?_
          by_cases hlk : l.val ≤ k.val
          · rw [(hsu x hx k l hlk).1, smul_zero]
          · push Not at hlk
            rw [hGi.2 l j (by omega), zero_smul]
        rw [hs0, smul_zero]
    · dsimp only [Φ', Ginv, gaugeTransformHiggs]
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
      by_cases hki : k.val < i.val
      · rw [hGi_inv.2 i k hki, zero_mul, zero_mul]
      · push Not at hki
        by_cases hlk : l.val ≤ k.val
        · rw [(hsu x hx k l hlk).2, mul_zero, zero_mul]
        · push Not at hlk
          rw [hGi.2 l j (by omega), mul_zero]
  refine ⟨hA'_c1, hΦ'_c, hsu', ?_⟩
  intro x hx y hy c
  have hγ_c : ContinuousOn c.γ (Icc 0 1) := fun t ht => (c.hasDeriv t ht).continuousWithinAt
  have hγ_ball : MapsTo c.γ (Icc 0 1) (Metric.closedBall 0 R) := fun t ht =>
    Metric.mem_closedBall.2 (by rw [dist_zero_right]; exact c.in_ball t ht)
  have hnγ_c : ContinuousOn (fun t => n ‖c.γ t‖) (Icc 0 1) :=
    hn.comp hγ_c.norm fun t ht => ⟨norm_nonneg _, c.in_ball t ht⟩
  have hM_c : ∀ i j : Fin N, ContinuousOn (fun t => connHiggsMatrix n A Φ c.γ c.γ' t i j)
      (Icc 0 1) := fun i j =>
    (ContinuousOn.inner (𝕜 := ℝ) ((hA i j).cont_A.comp hγ_c hγ_ball) c.cont_deriv).add
      ((((hΦ i j).comp hγ_c hγ_ball).mul hnγ_c).mul c.cont_deriv.norm)
  have hM_u : ∀ t ∈ Icc (0 : ℝ) 1, IsStrictlyUpperTriangular (connHiggsMatrix n A Φ c.γ c.γ' t) :=
    fun t ht i j hij => by
      obtain ⟨h1, h2⟩ := hsu (c.γ t) (hγ_ball ht) i j hij
      simp [connHiggsMatrix, h1, h2]
  have hM'_c : ∀ i j : Fin N, ContinuousOn (fun t => connHiggsMatrix n A' Φ' c.γ c.γ' t i j)
      (Icc 0 1) := fun i j => by
    obtain ⟨_, hA'⟩ := hA'_c1 i j
    exact (ContinuousOn.inner (𝕜 := ℝ) (hA'.cont_A.comp hγ_c hγ_ball) c.cont_deriv).add
      ((((hΦ'_c i j).comp hγ_c hγ_ball).mul hnγ_c).mul c.cont_deriv.norm)
  have hM'_u : ∀ t ∈ Icc (0 : ℝ) 1,
      IsStrictlyUpperTriangular (connHiggsMatrix n A' Φ' c.γ c.γ' t) := fun t ht i j hij => by
    obtain ⟨h1, h2⟩ := hsu' (c.γ t) (hγ_ball ht) i j hij
    simp [connHiggsMatrix, h1, h2]
  have hU_sol := (unipotentParallelTransport_isSol hM_c hM_u).1
  have hU'_sol := (unipotentParallelTransport_isSol hM'_c hM'_u).1
  have hGγ_d : ∀ i j : Fin N, ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun s => G (c.γ s) i j) (inner ℝ (gradG i j (c.γ t)) (c.γ' t)) t := by
    intro i j t ht
    have hcomp := (hG.hasFDeriv_G i j (c.γ t)
      (hγ_ball (Ioo_subset_Icc_self ht))).comp_hasDerivWithinAt
      t (c.hasDeriv t (Ioo_subset_Icc_self ht)) hγ_ball
    have h1 := hcomp.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    simpa [Function.comp_def, innerSL_apply_apply] using h1
  have hGinvγ_diff : ∀ i j : Fin N, ∀ t ∈ Ioo (0 : ℝ) 1,
      DifferentiableAt ℝ (fun s => Ginv (c.γ s) i j) t := by
    intro i j t ht
    have hcomp := (hGinv_d i j (c.γ t)
      (hγ_ball (Ioo_subset_Icc_self ht))).comp_hasDerivWithinAt
      t (c.hasDeriv t (Ioo_subset_Icc_self ht)) hγ_ball
    exact (hcomp.hasDerivAt (Icc_mem_nhds ht.1 ht.2)).differentiableAt
  obtain ⟨hV_sol, hV1⟩ := nonAbelian_glN_gauge_invariance hU_sol
    (fun i j => (hGinv_c i j).comp hγ_c hγ_ball)
    (fun t ht => ⟨mul_unipotentInv (hG.unipotent (c.γ t) (hγ_ball ht)),
      unipotentInv_mul (hG.unipotent (c.γ t) (hγ_ball ht))⟩)
    hGγ_d hGinvγ_diff (hG.bdry x hx) (hG.bdry y hy)
  have heq := unipotentParallelTransport_unique hM'_u hU'_sol hV_sol ⟨zero_le_one, le_rfl⟩
  exact heq.trans hV1

omit [CompleteSpace V] in
/-- Right group action law for `gaugeTransformConn` and `gaugeTransformHiggs` on unipotent gauges.
-/
private lemma gaugeTransform_mul {N : ℕ} {G H : V → Matrix (Fin N) (Fin N) ℝ}
    {gradG gradH : Fin N → Fin N → V → V}
    {A : Fin N → Fin N → V → V} {Φ : Fin N → Fin N → V → ℝ}
    {x : V} (hGx : IsUnipotent (G x)) (hHx : IsUnipotent (H x)) :
    (∀ i j : Fin N,
      gaugeTransformConn (fun z => G z * H z) (fun z => unipotentInv (G z * H z))
        (fun a b z => ∑ k : Fin N, (G z a k • gradH k b z + H z k b • gradG a k z)) A i j x =
        gaugeTransformConn H (fun z => unipotentInv (H z)) gradH
          (gaugeTransformConn G (fun z => unipotentInv (G z)) gradG A) i j x) ∧
    (∀ i j : Fin N,
      gaugeTransformHiggs (fun z => G z * H z) (fun z => unipotentInv (G z * H z)) Φ i j x =
        gaugeTransformHiggs H (fun z => unipotentInv (H z))
          (gaugeTransformHiggs G (fun z => unipotentInv (G z)) Φ) i j x) := by
  have hGHinv : unipotentInv (G x * H x) = unipotentInv (H x) * unipotentInv (G x) := by
    calc unipotentInv (G x * H x)
        = unipotentInv (G x * H x) * 1 := (Matrix.mul_one _).symm
      _ = unipotentInv (G x * H x) * (G x * (H x * unipotentInv (H x)) * unipotentInv (G x)) := by
          conv_rhs => rw [mul_unipotentInv hHx, Matrix.mul_one, mul_unipotentInv hGx]
      _ = (unipotentInv (G x * H x) * (G x * H x)) * (unipotentInv (H x) * unipotentInv (G x)) := by
          simp only [Matrix.mul_assoc]
      _ = unipotentInv (H x) * unipotentInv (G x) := by
          rw [unipotentInv_mul (isUnipotent_mul hGx hHx), Matrix.one_mul]
  have hGinvG : unipotentInv (G x) * G x = 1 := unipotentInv_mul hGx
  constructor
  · intro i j
    dsimp only [gaugeTransformConn]
    rw [hGHinv]
    have hL : ∑ k : Fin N, (unipotentInv (H x) * unipotentInv (G x)) i k •
          ((∑ m : Fin N, (G x k m • gradH m j x + H x m j • gradG k m x)) +
            ∑ l : Fin N, (G x * H x) l j • A k l x) =
        (∑ m : Fin N, unipotentInv (H x) i m • gradH m j x) +
        (∑ k : Fin N, ∑ m : Fin N,
          ((unipotentInv (H x) * unipotentInv (G x)) i k * H x m j) • gradG k m x) +
        (∑ k : Fin N, ∑ l : Fin N, ∑ m : Fin N,
          ((unipotentInv (H x) * unipotentInv (G x)) i k * G x l m * H x m j) • A k l x) := by
      simp_rw [smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_add,
        Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
      congr 1
      · congr 1
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [← Finset.sum_smul]
          congr 1
          have hmul : ∑ k : Fin N, (unipotentInv (H x) * unipotentInv (G x)) i k * G x k m =
              ((unipotentInv (H x) * unipotentInv (G x)) * G x) i m := by
            simp [Matrix.mul_apply]
          rw [hmul, Matrix.mul_assoc, hGinvG, Matrix.mul_one]
      · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        have hGH_lj : (G x * H x) l j = ∑ m : Fin N, G x l m * H x m j := by
          simp [Matrix.mul_apply]
        rw [hGH_lj, Finset.mul_sum, Finset.sum_smul]
        refine Finset.sum_congr rfl fun m _ => by rw [mul_assoc]
    have hR : ∑ p : Fin N, unipotentInv (H x) i p •
          (gradH p j x + ∑ m : Fin N, H x m j •
            ∑ k : Fin N, unipotentInv (G x) p k •
              (gradG k m x + ∑ l : Fin N, G x l m • A k l x)) =
        (∑ m : Fin N, unipotentInv (H x) i m • gradH m j x) +
        (∑ k : Fin N, ∑ m : Fin N,
          ((unipotentInv (H x) * unipotentInv (G x)) i k * H x m j) • gradG k m x) +
        (∑ k : Fin N, ∑ l : Fin N, ∑ m : Fin N,
          ((unipotentInv (H x) * unipotentInv (G x)) i k * G x l m * H x m j) • A k l x) := by
      simp_rw [smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_add,
        Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
      rw [add_assoc]
      congr 1
      congr 1
      · calc ∑ p : Fin N, ∑ m : Fin N, ∑ k : Fin N,
              (unipotentInv (H x) i p * (H x m j * unipotentInv (G x) p k)) • gradG k m x
            = ∑ m : Fin N, ∑ k : Fin N, ∑ p : Fin N,
              (unipotentInv (H x) i p * unipotentInv (G x) p k * H x m j) • gradG k m x := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => ?_
              refine Finset.sum_congr rfl fun p _ => by congr 1; ring
          _ = ∑ k : Fin N, ∑ m : Fin N,
              ((unipotentInv (H x) * unipotentInv (G x)) i k * H x m j) • gradG k m x := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
              rw [← Finset.sum_smul, ← Finset.sum_mul, Matrix.mul_apply]
      · calc ∑ p : Fin N, ∑ m : Fin N, ∑ k : Fin N, ∑ l : Fin N,
              (unipotentInv (H x) i p * (H x m j * (unipotentInv (G x) p k * G x l m))) • A k l x
            = ∑ m : Fin N, ∑ k : Fin N, ∑ l : Fin N, ∑ p : Fin N,
              (unipotentInv (H x) i p * unipotentInv (G x) p k * G x l m * H x m j) • A k l x := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun l _ => ?_
              refine Finset.sum_congr rfl fun p _ => by congr 1; ring
          _ = ∑ k : Fin N, ∑ l : Fin N, ∑ m : Fin N,
              ((unipotentInv (H x) * unipotentInv (G x)) i k * G x l m * H x m j) • A k l x := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
              rw [← Finset.sum_smul, ← Finset.sum_mul, ← Finset.sum_mul, Matrix.mul_apply]
    rw [hL, hR]
  · intro i j
    dsimp only [gaugeTransformHiggs]
    have hL : ∑ k : Fin N, ∑ l : Fin N, unipotentInv (G x * H x) i k * Φ k l x * (G x * H x) l j =
        (unipotentInv (G x * H x) * Matrix.of (fun k l => Φ k l x) * (G x * H x)) i j := by
      simp only [Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    have hR : ∑ p : Fin N, ∑ q : Fin N,
          unipotentInv (H x) i p *
            (∑ k : Fin N, ∑ l : Fin N, unipotentInv (G x) p k * Φ k l x * G x l q) * H x q j =
        (unipotentInv (H x) * (unipotentInv (G x) * Matrix.of (fun k l => Φ k l x) * G x) *
          H x) i j := by
      have hmid : ∀ p q : Fin N,
          (unipotentInv (G x) * Matrix.of (fun k l => Φ k l x) * G x) p q =
            ∑ k : Fin N, ∑ l : Fin N, unipotentInv (G x) p k * Φ k l x * G x l q := fun p q => by
        simp only [Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
      simp_rw [← hmid]
      simp only [Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hL, hR, hGHinv]
    simp only [Matrix.mul_assoc]

omit [CompleteSpace V] in
/-- Elementary superdiagonal unipotent gauge `H_d(x) = 1 - E_d(u(x))` supported purely on
superdiagonal `j - i = d` (`d ≥ 1`). -/
private def elemUnipotentGauge {N : ℕ} (d : ℕ) (u : Fin N → Fin N → V → ℝ) (x : V) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j =>
    (1 : Matrix (Fin N) (Fin N) ℝ) i j - if j.val = i.val + d then u i j x else 0

omit [CompleteSpace V] in
/-- Exact algebraic action of `elemUnipotentGauge d u` (`d ≥ 1`) on superdiagonals `≤ d`:
preserves all entries `j - i < d` and shifts `(A')_{i,j}` by `-∇u_{i,j}` on `j - i = d`! -/
private lemma elemUnipotentGauge_action {N : ℕ} {d : ℕ} (hd : 1 ≤ d)
    {u : Fin N → Fin N → V → ℝ} {gradu : Fin N → Fin N → V → V}
    {A : Fin N → Fin N → V → V} {Φ : Fin N → Fin N → V → ℝ} {x : V}
    (hsu : ∀ i j : Fin N, j.val ≤ i.val → A i j x = 0 ∧ Φ i j x = 0) :
    IsUnipotent (elemUnipotentGauge d u x) ∧
      (∀ i j : Fin N, j.val < i.val + d →
        gaugeTransformConn (elemUnipotentGauge d u)
          (fun z => unipotentInv (elemUnipotentGauge d u z))
          (fun a b z => if b.val = a.val + d then -gradu a b z else 0) A i j x = A i j x ∧
        gaugeTransformHiggs (elemUnipotentGauge d u)
          (fun z => unipotentInv (elemUnipotentGauge d u z))
          Φ i j x = Φ i j x) ∧
      (∀ i j : Fin N, j.val = i.val + d →
        gaugeTransformConn (elemUnipotentGauge d u)
          (fun z => unipotentInv (elemUnipotentGauge d u z))
          (fun a b z => if b.val = a.val + d then -gradu a b z else 0) A i j x =
            A i j x - gradu i j x ∧
        gaugeTransformHiggs (elemUnipotentGauge d u)
          (fun z => unipotentInv (elemUnipotentGauge d u z))
          Φ i j x = Φ i j x) := by
  have hHx : IsUnipotent (elemUnipotentGauge d u x) := by
    constructor
    · intro i
      simp only [elemUnipotentGauge, Matrix.of_apply, Matrix.one_apply_eq,
        ite_eq_right (show ¬(i.val = i.val + d) by omega), sub_zero]
    · intro i j hij
      have hne : i ≠ j := fun h => by rw [h] at hij; exact lt_irrefl _ hij
      simp only [elemUnipotentGauge, Matrix.of_apply, Matrix.one_apply, ite_eq_right hne,
        ite_eq_right (show ¬(j.val = i.val + d) by omega), sub_zero]
  have hH_entry : ∀ a b : Fin N, b.val < a.val + d →
      elemUnipotentGauge d u x a b = (1 : Matrix (Fin N) (Fin N) ℝ) a b := fun a b hab => by
    simp [elemUnipotentGauge, ite_eq_right (show ¬(b.val = a.val + d) by omega)]
  have hHinv_entry : ∀ a b : Fin N, b.val < a.val + d →
      unipotentInv (elemUnipotentGauge d u x) a b = (1 : Matrix (Fin N) (Fin N) ℝ) a b := by
    intro a b hab
    dsimp only [unipotentInv]
    rw [Matrix.sum_apply]
    have hU : ∀ p q : Fin N, q.val < p.val + d →
        (1 - elemUnipotentGauge d u x) p q = 0 := fun p q hpq => by
      rw [Matrix.sub_apply, hH_entry p q hpq, sub_self]
    have hUpow : ∀ k : ℕ, 1 ≤ k → ∀ p q : Fin N, q.val < p.val + d →
        ((1 - elemUnipotentGauge d u x) ^ k) p q = 0 := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        intro p q hpq
        cases k with
        | zero => rw [pow_one]; exact hU p q hpq
        | succ k' =>
          rw [pow_succ, Matrix.mul_apply]
          refine Finset.sum_eq_zero fun m _ => ?_
          by_cases hmq : q.val < m.val + d
          · rw [hU m q hmq, mul_zero]
          · push Not at hmq
            rw [ih (by omega) p m (by omega), zero_mul]
    have hNpos : 0 < N := lt_of_le_of_lt (Nat.zero_le _) a.isLt
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk0; exact hUpow k (Nat.pos_of_ne_zero hk0) a b hab
    · intro h0; exact (h0 (Finset.mem_range.2 hNpos)).elim
  have hHinv_u := unipotentInv_isUnipotent hHx
  refine ⟨hHx, ?_, ?_⟩
  · intro i j hij
    constructor
    · dsimp only [gaugeTransformConn]
      rw [Finset.sum_eq_single i]
      · rw [hHinv_u.1 i, one_smul, ite_eq_right (show ¬(j.val = i.val + d) by omega), zero_add,
          Finset.sum_eq_single j]
        · rw [hHx.1 j, one_smul]
        · intro l _ hlj
          by_cases hli : l.val ≤ i.val
          · rw [(hsu i l hli).1, smul_zero]
          · push Not at hli
            have hH0 : elemUnipotentGauge d u x l j = 0 := by
              rw [hH_entry l j (by omega), Matrix.one_apply, ite_eq_right hlj]
            rw [hH0, zero_smul]
        · intro hj; exact (hj (Finset.mem_univ j)).elim
      · intro k _ hki
        by_cases hki_lt : k.val < i.val
        · rw [hHinv_u.2 i k hki_lt, zero_smul]
        · push Not at hki_lt
          by_cases hkd : k.val < i.val + d
          · rw [hHinv_entry i k hkd, Matrix.one_apply, ite_eq_right (Ne.symm hki), zero_smul]
          · push Not at hkd
            rw [ite_eq_right (show ¬(j.val = k.val + d) by omega), zero_add]
            have hs0 : ∑ l : Fin N, elemUnipotentGauge d u x l j • A k l x = 0 := by
              refine Finset.sum_eq_zero fun l _ => ?_
              by_cases hlk : l.val ≤ k.val
              · rw [(hsu k l hlk).1, smul_zero]
              · push Not at hlk
                rw [hHx.2 l j (by omega), zero_smul]
            rw [hs0, smul_zero]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    · dsimp only [gaugeTransformHiggs]
      rw [Finset.sum_eq_single i]
      · simp_rw [hHinv_u.1 i, one_mul]
        rw [Finset.sum_eq_single j]
        · rw [hHx.1 j, mul_one]
        · intro l _ hlj
          by_cases hli : l.val ≤ i.val
          · rw [(hsu i l hli).2, zero_mul]
          · push Not at hli
            rw [hH_entry l j (by omega), Matrix.one_apply, ite_eq_right hlj, mul_zero]
        · intro hj; exact (hj (Finset.mem_univ j)).elim
      · intro k _ hki
        by_cases hki_lt : k.val < i.val
        · exact Finset.sum_eq_zero fun l _ => by rw [hHinv_u.2 i k hki_lt, zero_mul, zero_mul]
        · push Not at hki_lt
          have hki_ne : k.val ≠ i.val := Fin.val_ne_of_ne hki
          refine Finset.sum_eq_zero fun l _ => ?_
          by_cases hlk : l.val ≤ k.val
          · rw [(hsu k l hlk).2, mul_zero, zero_mul]
          · push Not at hlk
            by_cases hlj : j.val < l.val
            · rw [hHx.2 l j hlj, mul_zero]
            · push Not at hlj
              rw [hHinv_entry i k (by omega), Matrix.one_apply, ite_eq_right (Ne.symm hki),
                zero_mul, zero_mul]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
  · intro i j hij
    constructor
    · dsimp only [gaugeTransformConn]
      rw [Finset.sum_eq_single i]
      · rw [hHinv_u.1 i, one_smul, ite_eq_left hij, Finset.sum_eq_single j]
        · rw [hHx.1 j, one_smul]; abel
        · intro l _ hlj
          by_cases hli : l.val ≤ i.val
          · rw [(hsu i l hli).1, smul_zero]
          · push Not at hli
            rw [hH_entry l j (by omega), Matrix.one_apply, ite_eq_right hlj, zero_smul]
        · intro hj; exact (hj (Finset.mem_univ j)).elim
      · intro k _ hki
        by_cases hki_lt : k.val < i.val
        · rw [hHinv_u.2 i k hki_lt, zero_smul]
        · push Not at hki_lt
          have hki_ne : k.val ≠ i.val := Fin.val_ne_of_ne hki
          by_cases hkd : k.val < i.val + d
          · rw [hHinv_entry i k hkd, Matrix.one_apply, ite_eq_right (Ne.symm hki), zero_smul]
          · push Not at hkd
            rw [ite_eq_right (show ¬(j.val = k.val + d) by omega), zero_add]
            have hs0 : ∑ l : Fin N, elemUnipotentGauge d u x l j • A k l x = 0 := by
              refine Finset.sum_eq_zero fun l _ => ?_
              by_cases hlk : l.val ≤ k.val
              · rw [(hsu k l hlk).1, smul_zero]
              · push Not at hlk
                rw [hHx.2 l j (by omega), zero_smul]
            rw [hs0, smul_zero]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    · dsimp only [gaugeTransformHiggs]
      rw [Finset.sum_eq_single i]
      · simp_rw [hHinv_u.1 i, one_mul]
        rw [Finset.sum_eq_single j]
        · rw [hHx.1 j, mul_one]
        · intro l _ hlj
          by_cases hli : l.val ≤ i.val
          · rw [(hsu i l hli).2, zero_mul]
          · push Not at hli
            rw [hH_entry l j (by omega), Matrix.one_apply, ite_eq_right hlj, mul_zero]
        · intro hj; exact (hj (Finset.mem_univ j)).elim
      · intro k _ hki
        by_cases hki_lt : k.val < i.val
        · exact Finset.sum_eq_zero fun l _ => by rw [hHinv_u.2 i k hki_lt, zero_mul, zero_mul]
        · push Not at hki_lt
          have hki_ne : k.val ≠ i.val := Fin.val_ne_of_ne hki
          refine Finset.sum_eq_zero fun l _ => ?_
          by_cases hlk : l.val ≤ k.val
          · rw [(hsu k l hlk).2, mul_zero, zero_mul]
          · push Not at hlk
            by_cases hkd : k.val < i.val + d
            · rw [hHinv_entry i k hkd, Matrix.one_apply, ite_eq_right (Ne.symm hki),
                zero_mul, zero_mul]
            · push Not at hkd
              rw [hHx.2 l j (by omega), mul_zero]
      · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- **CROWN JEWEL — True Finite-Amplitude (ZERO Smallness!) Global 3D Curved-Metric Nonlinear
Unipotent `U_N(ℝ)` Non-Abelian Connection & Higgs Rigidity:**
For ANY matrix dimension `N : ℕ`, ANY `C²` simple Herglotz radial index `n` on `[0, R]` (arbitrary
amplitude, non-near-flat), ANY two `C¹` strictly upper-triangular matrix connections `A₁, A₂` and
`C⁰` strictly upper-triangular matrix Higgs fields `Φ₁, Φ₂` on `Metric.closedBall 0 R` (arbitrary
amplitude!), if their nonlinear boundary-to-boundary parallel-transport scattering matrices coincide
along EVERY minimizing `C¹` curve in `(B_R, n(‖x‖)² |dx|²)`, then **there exists a `C¹` unipotent
gauge transformation `G : E3 → U_N(ℝ)` with `G|_{S²_R} = 1`** such that:
1. `A₂ = G⁻¹ dG + G⁻¹ A₁ G` everywhere on `Metric.closedBall 0 R`, AND
2. `Φ₂ = G⁻¹ Φ₁ G` everywhere on `Metric.closedBall 0 R`! -/
theorem curved_herglotz_nonlinear_unipotent_nonAbelian_rigidity_3D {N : ℕ} {n : ℝ → ℝ} {R : ℝ}
    {A₁ A₂ : Fin N → Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {DA₁ DA₂ : Fin N → Fin N → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    {Φ₁ Φ₂ : Fin N → Fin N → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hR : 0 < R) (hH : IsC2SimpleHerglotzRadial n R)
    (hA₁ : ∀ i j : Fin N, IsC1VectorFieldOnBall (A₁ i j) (DA₁ i j) R)
    (hA₂ : ∀ i j : Fin N, IsC1VectorFieldOnBall (A₂ i j) (DA₂ i j) R)
    (hΦ₁ : ∀ i j : Fin N, ContinuousOn (Φ₁ i j) (Metric.closedBall 0 R))
    (hΦ₂ : ∀ i j : Fin N, ContinuousOn (Φ₂ i j) (Metric.closedBall 0 R))
    (hsu₁ : IsStrictlyUpperTriangularField A₁ Φ₁ (Metric.closedBall 0 R))
    (hsu₂ : IsStrictlyUpperTriangularField A₂ Φ₂ (Metric.closedBall 0 R))
    (hscat : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen n c.γ c.γ' = radialBdryDist n R x y →
        unipotentParallelTransport n A₁ Φ₁ c 1 = unipotentParallelTransport n A₂ Φ₂ c 1) :
    ∃ (G : EuclideanSpace ℝ (Fin 3) → Matrix (Fin N) (Fin N) ℝ)
      (gradG : Fin N → Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (DgradG : Fin N → Fin N → EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)),
      IsC1UnipotentGaugeOnBall G gradG DgradG R ∧
      (∀ i j : Fin N, ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
        gaugeTransformConn G (fun z => unipotentInv (G z)) gradG A₁ i j x = A₂ i j x) ∧
      (∀ i j : Fin N, ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
        gaugeTransformHiggs G (fun z => unipotentInv (G z)) Φ₁ i j x = Φ₂ i j x) := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  have hind : ∀ d : ℕ, ∃ (G : E3 → Matrix (Fin N) (Fin N) ℝ)
      (gradG : Fin N → Fin N → E3 → E3) (DgradG : Fin N → Fin N → E3 → E3 →L[ℝ] E3),
      IsC1UnipotentGaugeOnBall G gradG DgradG R ∧
      (∀ x ∈ Metric.closedBall (0 : E3) R, ∀ i j : Fin N, j.val < i.val + d →
        gaugeTransformConn G (fun z => unipotentInv (G z)) gradG A₁ i j x = A₂ i j x ∧
        gaugeTransformHiggs G (fun z => unipotentInv (G z)) Φ₁ i j x = Φ₂ i j x) := by
    intro d
    induction d with
    | zero =>
      refine ⟨fun _ => 1, fun _ _ _ => 0, fun _ _ _ => 0, isC1UnipotentGauge_one,
        fun x hx i j hij => ?_⟩
      have hlt : j.val < i.val := by omega
      obtain ⟨hA10, hΦ10⟩ := hsu₁ x hx i j hlt.le
      obtain ⟨hA20, hΦ20⟩ := hsu₂ x hx i j hlt.le
      constructor
      · dsimp only [gaugeTransformConn]
        rw [unipotentInv_one, Finset.sum_eq_single i]
        · rw [Matrix.one_apply_eq, one_smul, zero_add, Finset.sum_eq_single j]
          · rw [Matrix.one_apply_eq, one_smul, hA10, hA20]
          · intro l _ hlj; rw [Matrix.one_apply, ite_eq_right hlj, zero_smul]
          · intro hj; exact (hj (Finset.mem_univ j)).elim
        · intro k _ hki; rw [Matrix.one_apply, ite_eq_right (Ne.symm hki), zero_smul]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      · dsimp only [gaugeTransformHiggs]
        rw [unipotentInv_one, Finset.sum_eq_single i]
        · simp_rw [Matrix.one_apply_eq, one_mul]
          rw [Finset.sum_eq_single j]
          · rw [Matrix.one_apply_eq, mul_one, hΦ10, hΦ20]
          · intro l _ hlj; rw [Matrix.one_apply, ite_eq_right hlj, mul_zero]
          · intro hj; exact (hj (Finset.mem_univ j)).elim
        · intro k _ hki
          exact Finset.sum_eq_zero fun l _ => by
            rw [Matrix.one_apply, ite_eq_right (Ne.symm hki), zero_mul, zero_mul]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
    | succ d ih =>
      obtain ⟨G, gradG, DgradG, hG, hagree⟩ := ih
      let Ginv : E3 → Matrix (Fin N) (Fin N) ℝ := fun z => unipotentInv (G z)
      let A' := gaugeTransformConn G Ginv gradG A₁
      let Φ' := gaugeTransformHiggs G Ginv Φ₁
      obtain ⟨hA'_c1_ex, hΦ'_c, hsu', hinv_scat⟩ :=
        unipotent_gauge_preserves_and_invariance hH.simple.cont hA₁ hΦ₁ hsu₁ hG
      cases d with
      | zero =>
        refine ⟨G, gradG, DgradG, hG, fun x hx i j hij => ?_⟩
        obtain ⟨h1, h2⟩ := hsu' x hx i j (by omega)
        obtain ⟨h3, h4⟩ := hsu₂ x hx i j (by omega)
        exact ⟨h1.trans h3.symm, h2.trans h4.symm⟩
      | succ d' =>
        set d1 := d' + 1
        have hd1 : 1 ≤ d1 := Nat.succ_le_succ (Nat.zero_le d')
        choose DA' hDA' using hA'_c1_ex
        -- Extract vanishing Doppler X-ray difference on superdiagonal `j - i = d1`
        have hdop_d1 : ∀ i j : Fin N, j.val = i.val + d1 →
            (∀ x ∈ Metric.closedBall (0 : E3) R, Φ' i j x = Φ₂ i j x) ∧
            (∃ u : E3 → ℝ, ContinuousOn u (Metric.closedBall 0 R) ∧
              (∀ x ∈ Metric.sphere (0 : E3) R, u x = 0) ∧
              (∀ x ∈ Metric.ball (0 : E3) R,
                HasFDerivAt u (innerSL ℝ (A' i j x - A₂ i j x)) x)) := by
          intro i j hij
          have hpair := curved_herglotz_joint_doppler_difference_rigidity_3D hR hH
            (hΦ'_c i j) (hΦ₂ i j) (hDA' i j) (hA₂ i j) ?_
          · exact ⟨hpair.1, hpair.2.1⟩
          · intro x hx y hy c hmin
            have hγ_c : ContinuousOn c.γ (Icc 0 1) :=
              fun t ht => (c.hasDeriv t ht).continuousWithinAt
            have hγ_ball : MapsTo c.γ (Icc 0 1) (Metric.closedBall 0 R) := fun t ht =>
              Metric.mem_closedBall.2 (by rw [dist_zero_right]; exact c.in_ball t ht)
            have hnγ_c : ContinuousOn (fun t => n ‖c.γ t‖) (Icc 0 1) :=
              hH.simple.cont.comp hγ_c.norm fun t ht => ⟨norm_nonneg _, c.in_ball t ht⟩
            have hM'_c : ∀ a b : Fin N,
                ContinuousOn (fun t => connHiggsMatrix n A' Φ' c.γ c.γ' t a b) (Icc 0 1) :=
              fun a b =>
                (ContinuousOn.inner (𝕜 := ℝ) ((hDA' a b).cont_A.comp hγ_c hγ_ball) c.cont_deriv).add
                  ((((hΦ'_c a b).comp hγ_c hγ_ball).mul hnγ_c).mul c.cont_deriv.norm)
            have hM₂_c : ∀ a b : Fin N,
                ContinuousOn (fun t => connHiggsMatrix n A₂ Φ₂ c.γ c.γ' t a b) (Icc 0 1) :=
              fun a b =>
                (ContinuousOn.inner (𝕜 := ℝ) ((hA₂ a b).cont_A.comp hγ_c hγ_ball) c.cont_deriv).add
                  ((((hΦ₂ a b).comp hγ_c hγ_ball).mul hnγ_c).mul c.cont_deriv.norm)
            have hM'_u : ∀ t ∈ Icc (0 : ℝ) 1,
                IsStrictlyUpperTriangular (connHiggsMatrix n A' Φ' c.γ c.γ' t) :=
              fun t ht a b hab => by
                obtain ⟨h1, h2⟩ := hsu' (c.γ t) (hγ_ball ht) a b hab
                have h1' : A' a b (c.γ t) = 0 := h1
                have h2' : Φ' a b (c.γ t) = 0 := h2
                simp only [connHiggsMatrix, Matrix.of_apply, h1', h2', inner_zero_left,
                  zero_mul, add_zero]
            have hM₂_u : ∀ t ∈ Icc (0 : ℝ) 1,
                IsStrictlyUpperTriangular (connHiggsMatrix n A₂ Φ₂ c.γ c.γ' t) :=
              fun t ht a b hab => by
                obtain ⟨h1, h2⟩ := hsu₂ (c.γ t) (hγ_ball ht) a b hab
                simp only [connHiggsMatrix, Matrix.of_apply, h1, h2, inner_zero_left,
                  zero_mul, add_zero]
            obtain ⟨hU'_sol, hU'_u⟩ := unipotentParallelTransport_isSol hM'_c hM'_u
            obtain ⟨hU₂_sol, hU₂_u⟩ := unipotentParallelTransport_isSol hM₂_c hM₂_u
            let U' := unipotentParallelTransport n A' Φ' c
            let W' : ℝ → Matrix (Fin N) (Fin N) ℝ := fun t => unipotentInv (U' t)
            let U₂ := unipotentParallelTransport n A₂ Φ₂ c
            have hW'_c : ∀ a b : Fin N, ContinuousOn (fun t => W' t a b) (Icc 0 1) := by
              have hpow_c : ∀ k : ℕ, ∀ a b : Fin N,
                  ContinuousOn (fun t => ((1 - U' t) ^ k) a b) (Icc 0 1) := by
                intro k
                induction k with
                | zero => intro a b; exact continuousOn_const
                | succ k ihk =>
                  intro a b
                  have hsub : ∀ p q : Fin N,
                      ContinuousOn (fun t => (1 - U' t) p q) (Icc 0 1) := fun p q =>
                    ((continuousOn_const (c := (1 : Matrix (Fin N) (Fin N) ℝ) p q)).sub
                      (hU'_sol.1 p q)).congr fun t _ => (Matrix.sub_apply _ _ p q).symm
                  exact (continuousOn_matrix_mul ihk hsub a b).congr
                    fun t _ => by simp [pow_succ]
              intro a b
              exact (continuousOn_finsetSum (Finset.range N) fun k _ => hpow_c k a b).congr
                fun t _ => by simp [W', unipotentInv, Matrix.sum_apply]
            have hW'_diff : ∀ a b : Fin N, ∀ t ∈ Ioo (0 : ℝ) 1,
                DifferentiableAt ℝ (fun s => W' s a b) t := by
              have hpow_d : ∀ k : ℕ, ∀ a b : Fin N, ∀ t ∈ Ioo (0 : ℝ) 1,
                  DifferentiableAt ℝ (fun s => ((1 - U' s) ^ k) a b) t := by
                intro k
                induction k with
                | zero => intro _ _ _ _; exact differentiableAt_const _
                | succ k ihk =>
                  intro a b t ht
                  have h1 : DifferentiableAt ℝ
                      (fun s => ∑ m : Fin N, ((1 - U' s) ^ k) a m * (1 - U' s) m b) t :=
                    DifferentiableAt.fun_sum fun m _ =>
                      (ihk a m t ht).mul
                        ((differentiableAt_const _).sub (hU'_sol.2.1 m b t ht).differentiableAt)
                  exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
                    simp [pow_succ, Matrix.mul_apply])
              intro a b t ht
              have h1 : DifferentiableAt ℝ
                  (fun s => ∑ k ∈ Finset.range N, ((1 - U' s) ^ k) a b) t :=
                DifferentiableAt.fun_sum fun k _ => hpow_d k a b t ht
              exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
                simp [W', unipotentInv, Matrix.sum_apply])
            have hid := nonAbelian_pseudolinearization_identity hU'_sol hU₂_sol hW'_c
              (fun t ht => ⟨unipotentInv_mul (hU'_u t ht), mul_unipotentInv (hU'_u t ht)⟩)
              hW'_diff hM'_c hM₂_c i j
            have hU'_eq_U₂ : U' 1 = U₂ 1 := (hinv_scat x hx y hy c).trans (hscat x hx y hy c hmin)
            dsimp only [U', U₂] at hU'_eq_U₂
            rw [← hU'_eq_U₂] at hid
            have hW1U1 : W' 1 * unipotentParallelTransport n A' Φ' c 1 = 1 :=
              unipotentInv_mul (hU'_u 1 ⟨zero_le_one, le_rfl⟩)
            rw [hW1U1, sub_self, Matrix.zero_apply] at hid
            -- On superdiagonal `j - i = d1`, `W' * (M' - M₂) * U₂` collapses to `(M' - M₂)_{i,j}`!
            have hcoll : ∀ t ∈ Icc (0 : ℝ) 1,
                (W' t * (connHiggsMatrix n A' Φ' c.γ c.γ' t -
                  connHiggsMatrix n A₂ Φ₂ c.γ c.γ' t) *
                  unipotentParallelTransport n A₂ Φ₂ c t) i j =
                connHiggsMatrix n A' Φ' c.γ c.γ' t i j -
                  connHiggsMatrix n A₂ Φ₂ c.γ c.γ' t i j := by
              intro t ht
              have hW'u : IsUnipotent (W' t) := unipotentInv_isUnipotent (hU'_u t ht)
              have hU₂u : IsUnipotent (unipotentParallelTransport n A₂ Φ₂ c t) := hU₂_u t ht
              have hMdiff0 : ∀ k l : Fin N, l.val < k.val + d1 →
                  (connHiggsMatrix n A' Φ' c.γ c.γ' t -
                    connHiggsMatrix n A₂ Φ₂ c.γ c.γ' t) k l = 0 := by
                intro k l hkl
                obtain ⟨hA_eq, hΦ_eq⟩ := hagree (c.γ t) (hγ_ball ht) k l hkl
                have hA' : A' k l (c.γ t) = A₂ k l (c.γ t) := hA_eq
                have hΦ' : Φ' k l (c.γ t) = Φ₂ k l (c.γ t) := hΦ_eq
                simp only [connHiggsMatrix, Matrix.sub_apply, Matrix.of_apply, hA', hΦ', sub_self]
              simp only [Matrix.mul_apply]
              rw [Finset.sum_eq_single j]
              · rw [hU₂u.1 j, mul_one, Finset.sum_eq_single i]
                · rw [hW'u.1 i, one_mul, Matrix.sub_apply]
                · intro k _ hki
                  by_cases hki_lt : k.val < i.val
                  · rw [hW'u.2 i k hki_lt, zero_mul]
                  · push Not at hki_lt
                    rw [hMdiff0 k j (by omega), mul_zero]
                · intro hi; exact (hi (Finset.mem_univ i)).elim
              · intro l _ hlj
                by_cases hlj_gt : j.val < l.val
                · rw [hU₂u.2 l j hlj_gt, mul_zero]
                · push Not at hlj_gt
                  have hlj_ne : l.val ≠ j.val := Fin.val_ne_of_ne hlj
                  have hs0 : ∑ k : Fin N, W' t i k *
                      (connHiggsMatrix n A' Φ' c.γ c.γ' t -
                        connHiggsMatrix n A₂ Φ₂ c.γ c.γ' t) k l = 0 := by
                    refine Finset.sum_eq_zero fun k _ => ?_
                    by_cases hki_lt : k.val < i.val
                    · rw [hW'u.2 i k hki_lt, zero_mul]
                    · push Not at hki_lt
                      rw [hMdiff0 k l (by omega), mul_zero]
                  rw [hs0, zero_mul]
              · intro hj; exact (hj (Finset.mem_univ j)).elim
            have hint_sub : ∫ t in (0 : ℝ)..1,
                (connHiggsMatrix n A' Φ' c.γ c.γ' t i j -
                  connHiggsMatrix n A₂ Φ₂ c.γ c.γ' t i j) = 0 := by
              have hceq : (∫ t in (0 : ℝ)..1,
                  (W' t * (connHiggsMatrix n A' Φ' c.γ c.γ' t -
                    connHiggsMatrix n A₂ Φ₂ c.γ c.γ' t) *
                    unipotentParallelTransport n A₂ Φ₂ c t) i j) =
                  ∫ t in (0 : ℝ)..1,
                    (connHiggsMatrix n A' Φ' c.γ c.γ' t i j -
                      connHiggsMatrix n A₂ Φ₂ c.γ c.γ' t i j) :=
                intervalIntegral.integral_congr fun t ht => by
                  rw [uIcc_of_le zero_le_one] at ht; exact hcoll t ht
              exact hceq.symm.trans hid.symm
            rw [intervalIntegral.integral_sub
              ((hM'_c i j).intervalIntegrable_of_Icc (μ := volume) zero_le_one)
              ((hM₂_c i j).intervalIntegrable_of_Icc (μ := volume) zero_le_one),
              integral_connHiggsMatrix_eq_matrixDopplerXRay hH.simple.cont c
                (fun a b => (hDA' a b).cont_A.comp hγ_c hγ_ball)
                (fun a b => (hΦ'_c a b).comp hγ_c hγ_ball) i j,
              integral_connHiggsMatrix_eq_matrixDopplerXRay hH.simple.cont c
                (fun a b => (hA₂ a b).cont_A.comp hγ_c hγ_ball)
                (fun a b => (hΦ₂ a b).comp hγ_c hγ_ball) i j] at hint_sub
            exact sub_eq_zero.1 hint_sub
        -- Assemble elementary unipotent gauge `H = elemUnipotentGauge d1 u` on `closedBall 0 R`
        let u : Fin N → Fin N → E3 → ℝ := fun i j =>
          if h : j.val = i.val + d1 then Classical.choose (hdop_d1 i j h).2 else 0
        have hu_prop : ∀ i j : Fin N, ∀ h : j.val = i.val + d1,
            ContinuousOn (u i j) (Metric.closedBall 0 R) ∧
            (∀ x ∈ Metric.sphere (0 : E3) R, u i j x = 0) ∧
            (∀ x ∈ Metric.closedBall (0 : E3) R,
              HasFDerivWithinAt (u i j) (innerSL ℝ (A' i j x - A₂ i j x))
                (Metric.closedBall 0 R) x) := by
          intro i j hij
          have hspec := Classical.choose_spec (hdop_d1 i j hij).2
          have hu_eq : u i j = Classical.choose (hdop_d1 i j hij).2 := dite_eq_left hij
          rw [hu_eq]
          exact ⟨hspec.1, hspec.2.1,
            hasFDerivWithinAt_closedBall_of_ball hspec.1
              ((hDA' i j).cont_A.sub (hA₂ i j).cont_A) hspec.2.2⟩
        let H := elemUnipotentGauge d1 u
        let gradH : Fin N → Fin N → E3 → E3 :=
          fun i j x => if j.val = i.val + d1 then -(A' i j x - A₂ i j x) else 0
        let DgradH : Fin N → Fin N → E3 → E3 →L[ℝ] E3 :=
          fun i j x => if j.val = i.val + d1 then -(DA' i j x - DA₂ i j x) else 0
        have hH_gauge : IsC1UnipotentGaugeOnBall H gradH DgradH R := by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro x hx
            exact (elemUnipotentGauge_action hd1 (u := u)
              (gradu := fun i j z => A' i j z - A₂ i j z) (hsu' x hx)).1
          · intro x hx
            ext i j
            simp only [H, elemUnipotentGauge, Matrix.of_apply]
            split_ifs with hij
            · rw [(hu_prop i j hij).2.1 x hx, sub_zero]
            · rw [sub_zero]
          · intro i j
            by_cases hij : j.val = i.val + d1
            · exact ((continuousOn_const (c := (1 : Matrix (Fin N) (Fin N) ℝ) i j)).sub
                (hu_prop i j hij).1).congr fun x _ => by simp [H, elemUnipotentGauge, hij]
            · exact (continuousOn_const (c := (1 : Matrix (Fin N) (Fin N) ℝ) i j)).congr
                fun x _ => by simp [H, elemUnipotentGauge, hij]
          · intro i j x hx
            by_cases hij : j.val = i.val + d1
            · have h1 := (hasFDerivWithinAt_const (𝕜 := ℝ) ((1 : Matrix (Fin N) (Fin N) ℝ) i j) x
                (Metric.closedBall 0 R)).fun_sub ((hu_prop i j hij).2.2 x hx)
              have hfun : (fun z => H z i j) =
                  fun z => (1 : Matrix (Fin N) (Fin N) ℝ) i j - u i j z := by
                funext z; simp [H, elemUnipotentGauge, hij]
              rw [hfun]
              convert h1 using 1
              ext w; simp [gradH, hij, innerSL_apply_apply]
            · have hfun : (fun z => H z i j) = fun _ => (1 : Matrix (Fin N) (Fin N) ℝ) i j := by
                funext z; simp [H, elemUnipotentGauge, hij]
              rw [hfun]
              have h1 := hasFDerivWithinAt_const (𝕜 := ℝ) ((1 : Matrix (Fin N) (Fin N) ℝ) i j) x
                (Metric.closedBall 0 R)
              simpa [gradH, hij] using h1
          · intro i j
            by_cases hij : j.val = i.val + d1
            · refine ⟨fun x hx => ?_, ?_, ?_⟩
              · have h1 := (((hDA' i j).hasFDeriv x hx).fun_sub ((hA₂ i j).hasFDeriv x hx)).fun_neg
                have hfeq : gradH i j = fun z => -(A' i j z - A₂ i j z) := by
                  funext z; simp [gradH, hij]
                rw [hfeq]; simpa [DgradH, hij] using h1
              · have hfeq : gradH i j = fun z => -(A' i j z - A₂ i j z) := by
                  funext z; simp [gradH, hij]
                rw [hfeq]; exact ((hDA' i j).cont_A.sub (hA₂ i j).cont_A).neg
              · have hfeq : DgradH i j = fun z => -(DA' i j z - DA₂ i j z) := by
                  funext z; simp [DgradH, hij]
                rw [hfeq]; exact ((hDA' i j).cont_DA.sub (hA₂ i j).cont_DA).neg
            · refine ⟨fun x _ => ?_, ?_, ?_⟩
              · simpa [gradH, DgradH, hij] using
                  hasFDerivWithinAt_const (𝕜 := ℝ) (0 : E3) x (Metric.closedBall 0 R)
              · simpa [gradH, hij] using
                  (continuousOn_const : ContinuousOn (fun _ : E3 => (0 : E3)) _)
              · simpa [DgradH, hij] using
                  (continuousOn_const : ContinuousOn (fun _ : E3 => (0 : E3 →L[ℝ] E3)) _)
          · intro x _ i j hij
            simp [gradH, show ¬(j.val = i.val + d1) by omega]
        obtain ⟨DgradGH, hGH_gauge⟩ := isC1UnipotentGauge_mul hG hH_gauge
        refine ⟨fun x => G x * H x,
          fun i j x => ∑ k : Fin N, (G x i k • gradH k j x + H x k j • gradG i k x),
          DgradGH, hGH_gauge, fun x hx i j hij => ?_⟩
        obtain ⟨hmulA, hmulΦ⟩ := gaugeTransform_mul (A := A₁) (Φ := Φ₁)
          (gradG := gradG) (gradH := gradH) (hG.unipotent x hx) (hH_gauge.unipotent x hx)
        rw [hmulA i j, hmulΦ i j]
        obtain ⟨_, hlt_act, heq_act⟩ := elemUnipotentGauge_action hd1 (u := u)
          (gradu := fun a b z => A' a b z - A₂ a b z) (hsu' x hx)
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hij) with hlt | heq
        · rw [(hlt_act i j hlt).1, (hlt_act i j hlt).2]
          exact hagree x hx i j hlt
        · rw [(heq_act i j heq).1, (heq_act i j heq).2]
          exact ⟨by abel, (hdop_d1 i j heq).1 x hx⟩
  obtain ⟨G, gradG, DgradG, hG, hagree⟩ := hind N
  refine ⟨G, gradG, DgradG, hG,
    fun i j x hx => (hagree x hx i j (by omega)).1,
    fun i j x hx => (hagree x hx i j (by omega)).2⟩

/-! ## Section 5: Outer-Shell Nonlinear Unipotent Rigidity, Cloaking & `quadIndex 1 10` Witness -/

/-- Smooth `C²` quintic Hermite transition polynomial `10 s³ - 15 s⁴ + 6 s⁵` (`p(0)=p'(0)=p''(0)=0`,
`p(1)=1, p'(1)=p''(1)=0`). -/
private def hermite5 (s : ℝ) : ℝ := 10 * s ^ 3 - 15 * s ^ 4 + 6 * s ^ 5

/-- Derivative `30 s² (1 - s)²` of `hermite5`. -/
private def hermite5' (s : ℝ) : ℝ := 30 * s ^ 2 * (1 - s) ^ 2

/-- Second derivative `60 s (1 - s) (1 - 2 s)` of `hermite5`. -/
private def hermite5'' (s : ℝ) : ℝ := 60 * s * (1 - s) * (1 - 2 * s)

private lemma hasDerivAt_hermite5 (s : ℝ) : HasDerivAt hermite5 (hermite5' s) s := by
  have h1 := (((hasDerivAt_pow 3 s).const_mul 10).sub ((hasDerivAt_pow 4 s).const_mul 15)).add
    ((hasDerivAt_pow 5 s).const_mul 6)
  exact h1.congr_deriv (by dsimp only [hermite5']; ring)

private lemma hasDerivAt_hermite5' (s : ℝ) : HasDerivAt hermite5' (hermite5'' s) s := by
  have h1 := ((hasDerivAt_pow 2 s).const_mul 30).fun_mul
    (((hasDerivAt_id' s).const_sub (1 : ℝ)).fun_pow 2)
  exact h1.congr_deriv (by dsimp only [hermite5'']; ring)

/-- `C²` radial cutoff equal to `0` on `(-∞, a]` and `1` on `[b, ∞)` for `0 < a < b`. -/
private def radialCutoff (a b r : ℝ) : ℝ :=
  if r ≤ a then 0 else if b ≤ r then 1 else hermite5 ((r - a) / (b - a))

private def radialCutoff' (a b r : ℝ) : ℝ :=
  if r ≤ a then 0 else if b ≤ r then 0 else hermite5' ((r - a) / (b - a)) / (b - a)

private def radialCutoff'' (a b r : ℝ) : ℝ :=
  if r ≤ a then 0 else if b ≤ r then 0 else hermite5'' ((r - a) / (b - a)) / (b - a) ^ 2

private lemma hasDerivAt_radialCutoff {a b : ℝ} (hab : a < b) (r : ℝ) :
    HasDerivAt (radialCutoff a b) (radialCutoff' a b r) r := by
  have hba : 0 < b - a := sub_pos.2 hab
  by_cases hra : r < a
  · refine (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq ?_ |> fun h => by
      simpa [radialCutoff', hra.le] using h
    filter_upwards [Iio_mem_nhds hra] with t ht
    have ht' : t < a := ht
    simp [radialCutoff, ht'.le]
  · push Not at hra
    by_cases hrb : b < r
    · refine (hasDerivAt_const r (1 : ℝ)).congr_of_eventuallyEq ?_ |> fun h => by
        simpa [radialCutoff', show ¬(r ≤ a) by linarith, hrb.le] using h
      filter_upwards [Ioi_mem_nhds hrb] with t ht
      have ht' : b < t := ht
      simp [radialCutoff, show ¬(t ≤ a) by linarith, ht'.le]
    · push Not at hrb
      rcases eq_or_lt_of_le hra with hra_eq | hra_lt
      · rw [← hra_eq]
        rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
        intro ε hε
        let δ : ℝ := min (b - a) (min 1 (ε * (b - a) ^ 3 / 31))
        have hδ : 0 < δ := by positivity
        rw [Metric.eventually_nhds_iff]
        refine ⟨δ, hδ, fun t hdt => ?_⟩
        rw [Real.dist_eq] at hdt
        simp only [radialCutoff', le_refl, ↓reduceIte, radialCutoff, sub_zero, smul_eq_mul,
          mul_zero, Real.norm_eq_abs]
        by_cases hta : t ≤ a
        · simp [hta, mul_nonneg hε.le (abs_nonneg _)]
        · push Not at hta
          have htb : t < b := by
            have h1 : t - a < δ := lt_of_le_of_lt (le_abs_self _) hdt
            have h2 : δ ≤ b - a := min_le_left _ _
            linarith
          rw [ite_eq_right (not_le.2 hta), ite_eq_right (not_le.2 htb)]
          set s := (t - a) / (b - a)
          have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.2 hta.le) hba.le
          have hs1 : s ≤ 1 := (div_le_one hba).2 (by linarith)
          have hbd : |hermite5 s| ≤ 31 * s ^ 3 := by
            dsimp only [hermite5]
            have h4 : s ^ 4 ≤ s ^ 3 := by nlinarith [pow_nonneg hs0 3, hs1]
            have h5 : s ^ 5 ≤ s ^ 3 := by nlinarith [pow_nonneg hs0 3, sq_nonneg s, hs1]
            rw [abs_le]; constructor <;> nlinarith [pow_nonneg hs0 3]
          have hta_abs : |t - a| = t - a := abs_of_pos (sub_pos.2 hta)
          rw [hta_abs]
          have hta_le1 : t - a ≤ 1 := (lt_of_le_of_lt (le_abs_self _) hdt).le.trans
            ((min_le_right _ _).trans (min_le_left _ _))
          have hta_le2 : t - a ≤ ε * (b - a) ^ 3 / 31 :=
            (lt_of_le_of_lt (le_abs_self _) hdt).le.trans
              ((min_le_right _ _).trans (min_le_right _ _))
          have hs3 : 31 * s ^ 3 ≤ ε * (t - a) := by
            dsimp only [s]; rw [div_pow]
            have hcub : (t - a) ^ 3 ≤ (t - a) * (ε * (b - a) ^ 3 / 31) := by
              have hsq : (t - a) ^ 2 ≤ t - a := by nlinarith [sub_pos.2 hta]
              nlinarith [sub_pos.2 hta]
            have h3 : 31 * ((t - a) ^ 3 / (b - a) ^ 3) = 31 * (t - a) ^ 3 / (b - a) ^ 3 := by ring
            rw [h3, div_le_iff₀ (pow_pos hba 3)]
            linarith
          exact hbd.trans hs3
      · rcases eq_or_lt_of_le hrb with hrb_eq | hrb_lt
        · rw [hrb_eq]
          rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
          intro ε hε
          let δ : ℝ := min (b - a) (min 1 (ε * (b - a) ^ 3 / 31))
          have hδ : 0 < δ := by positivity
          rw [Metric.eventually_nhds_iff]
          refine ⟨δ, hδ, fun t hdt => ?_⟩
          rw [Real.dist_eq] at hdt
          simp only [radialCutoff', show ¬(b ≤ a) by linarith, le_refl, ↓reduceIte, radialCutoff,
            smul_eq_mul, mul_zero, sub_zero, Real.norm_eq_abs]
          by_cases htb : b ≤ t
          · simp [show ¬(t ≤ a) by linarith, htb, mul_nonneg hε.le (abs_nonneg _)]
          · push Not at htb
            have hta : a < t := by
              have h1 : b - t < δ := lt_of_le_of_lt (by rw [abs_sub_comm]; exact le_abs_self _) hdt
              have h2 : δ ≤ b - a := min_le_left _ _
              linarith
            rw [ite_eq_right (not_le.2 hta), ite_eq_right (not_le.2 htb)]
            set u := (b - t) / (b - a)
            have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.2 htb.le) hba.le
            have hu1 : u ≤ 1 := (div_le_one hba).2 (by linarith)
            have hsym : hermite5 ((t - a) / (b - a)) - 1 = -hermite5 u := by
              have hsu : (t - a) / (b - a) = 1 - u := by dsimp only [u]; field_simp [hba.ne']; ring
              rw [hsu]; dsimp only [hermite5]; ring
            rw [hsym, abs_neg]
            have hbd : |hermite5 u| ≤ 31 * u ^ 3 := by
              dsimp only [hermite5]
              have h4 : u ^ 4 ≤ u ^ 3 := by nlinarith [pow_nonneg hu0 3, hu1]
              have h5 : u ^ 5 ≤ u ^ 3 := by nlinarith [pow_nonneg hu0 3, sq_nonneg u, hu1]
              rw [abs_le]; constructor <;> nlinarith [pow_nonneg hu0 3]
            have htb_abs : |t - b| = b - t := by
              rw [abs_sub_comm, abs_of_pos (sub_pos.2 htb)]
            rw [htb_abs]
            have hbt_le1 : b - t ≤ 1 := (lt_of_le_of_lt (by rw [abs_sub_comm]; exact le_abs_self _)
              hdt).le.trans ((min_le_right _ _).trans (min_le_left _ _))
            have hbt_le2 : b - t ≤ ε * (b - a) ^ 3 / 31 :=
              (lt_of_le_of_lt (by rw [abs_sub_comm]; exact le_abs_self _) hdt).le.trans
                ((min_le_right _ _).trans (min_le_right _ _))
            have hu3 : 31 * u ^ 3 ≤ ε * (b - t) := by
              dsimp only [u]; rw [div_pow]
              have hcub : (b - t) ^ 3 ≤ (b - t) * (ε * (b - a) ^ 3 / 31) := by
                have hsq : (b - t) ^ 2 ≤ b - t := by nlinarith [sub_pos.2 htb]
                nlinarith [sub_pos.2 htb]
              have h3 : 31 * ((b - t) ^ 3 / (b - a) ^ 3) = 31 * (b - t) ^ 3 / (b - a) ^ 3 := by
                ring
              rw [h3, div_le_iff₀ (pow_pos hba 3)]
              linarith
            exact hbd.trans hu3
        · -- Interior `a < r < b`
          have hlin : HasDerivAt (fun t => (t - a) / (b - a)) (1 / (b - a)) r := by
            have h1 := ((hasDerivAt_id' r).sub_const a).div_const (b - a)
            exact h1.congr_deriv (by ring)
          have hcomp := (hasDerivAt_hermite5 ((r - a) / (b - a))).comp r hlin
          refine (hcomp.congr_of_eventuallyEq ?_).congr_deriv (by
            simp [radialCutoff', not_le.2 hra_lt, not_le.2 hrb_lt]; ring)
          filter_upwards [Ioo_mem_nhds hra_lt hrb_lt] with t ht
          simp [radialCutoff, not_le.2 ht.1, not_le.2 ht.2]

private lemma hasDerivAt_radialCutoff' {a b : ℝ} (hab : a < b) (r : ℝ) :
    HasDerivAt (radialCutoff' a b) (radialCutoff'' a b r) r := by
  have hba : 0 < b - a := sub_pos.2 hab
  by_cases hra : r < a
  · refine (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq ?_ |> fun h => by
      simpa [radialCutoff'', hra.le] using h
    filter_upwards [Iio_mem_nhds hra] with t ht
    have ht' : t < a := ht
    simp [radialCutoff', ht'.le]
  · push Not at hra
    by_cases hrb : b < r
    · refine (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq ?_ |> fun h => by
        simpa [radialCutoff'', show ¬(r ≤ a) by linarith, hrb.le] using h
      filter_upwards [Ioi_mem_nhds hrb] with t ht
      have ht' : b < t := ht
      simp [radialCutoff', show ¬(t ≤ a) by linarith, ht'.le]
    · push Not at hrb
      rcases eq_or_lt_of_le hra with hra_eq | hra_lt
      · rw [← hra_eq]
        rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
        intro ε hε
        let δ : ℝ := min (b - a) (ε * (b - a) ^ 3 / 30)
        have hδ : 0 < δ := by positivity
        rw [Metric.eventually_nhds_iff]
        refine ⟨δ, hδ, fun t hdt => ?_⟩
        rw [Real.dist_eq] at hdt
        simp only [radialCutoff'', le_refl, ↓reduceIte, radialCutoff', sub_zero, smul_eq_mul,
          mul_zero, Real.norm_eq_abs]
        by_cases hta : t ≤ a
        · simp [hta, mul_nonneg hε.le (abs_nonneg _)]
        · push Not at hta
          have htb : t < b := by
            have h1 : t - a < δ := lt_of_le_of_lt (le_abs_self _) hdt
            linarith [min_le_left (b - a) (ε * (b - a) ^ 3 / 30)]
          rw [ite_eq_right (not_le.2 hta), ite_eq_right (not_le.2 htb)]
          set s := (t - a) / (b - a)
          have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.2 hta.le) hba.le
          have hs1 : s ≤ 1 := (div_le_one hba).2 (by linarith)
          have hta_abs : |t - a| = t - a := abs_of_pos (sub_pos.2 hta)
          rw [hta_abs, abs_div, abs_of_pos hba,
            abs_of_nonneg (by dsimp only [hermite5']; positivity)]
          have hle1 : hermite5' s ≤ 30 * s ^ 2 := by
            dsimp only [hermite5']
            have h1s : (1 - s) ^ 2 ≤ 1 := by nlinarith
            nlinarith [sq_nonneg s]
          have hta_le : t - a ≤ ε * (b - a) ^ 3 / 30 :=
            (lt_of_le_of_lt (le_abs_self _) hdt).le.trans (min_le_right _ _)
          calc hermite5' s / (b - a) ≤ 30 * s ^ 2 / (b - a) :=
                div_le_div_of_nonneg_right hle1 hba.le
            _ = 30 * (t - a) ^ 2 / (b - a) ^ 3 := by dsimp only [s]; field_simp [hba.ne']
            _ ≤ ε * (t - a) := by
                rw [div_le_iff₀ (pow_pos hba 3)]; nlinarith [sub_pos.2 hta]
      · rcases eq_or_lt_of_le hrb with hrb_eq | hrb_lt
        · rw [hrb_eq]
          rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
          intro ε hε
          let δ : ℝ := min (b - a) (ε * (b - a) ^ 3 / 30)
          have hδ : 0 < δ := by positivity
          rw [Metric.eventually_nhds_iff]
          refine ⟨δ, hδ, fun t hdt => ?_⟩
          rw [Real.dist_eq] at hdt
          simp only [radialCutoff'', show ¬(b ≤ a) by linarith, le_refl, ↓reduceIte, radialCutoff',
            sub_zero, smul_eq_mul, mul_zero, Real.norm_eq_abs]
          by_cases htb : b ≤ t
          · simp [show ¬(t ≤ a) by linarith, htb, mul_nonneg hε.le (abs_nonneg _)]
          · push Not at htb
            have hta : a < t := by
              have h1 : b - t < δ := lt_of_le_of_lt (by rw [abs_sub_comm]; exact le_abs_self _) hdt
              linarith [min_le_left (b - a) (ε * (b - a) ^ 3 / 30)]
            rw [ite_eq_right (not_le.2 hta), ite_eq_right (not_le.2 htb)]
            set u := (b - t) / (b - a)
            have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.2 htb.le) hba.le
            have hu1 : u ≤ 1 := (div_le_one hba).2 (by linarith)
            have hsym : hermite5' ((t - a) / (b - a)) = hermite5' u := by
              have hsu : (t - a) / (b - a) = 1 - u := by dsimp only [u]; field_simp [hba.ne']; ring
              rw [hsu]; dsimp only [hermite5']; ring
            rw [hsym, abs_div, abs_of_pos hba,
              abs_of_nonneg (by dsimp only [hermite5']; positivity)]
            have htb_abs : |t - b| = b - t := by rw [abs_sub_comm, abs_of_pos (sub_pos.2 htb)]
            rw [htb_abs]
            have hle1 : hermite5' u ≤ 30 * u ^ 2 := by
              dsimp only [hermite5']; have h1u : (1 - u) ^ 2 ≤ 1 := by nlinarith
              nlinarith [sq_nonneg u]
            have hbt_le : b - t ≤ ε * (b - a) ^ 3 / 30 :=
              (lt_of_le_of_lt (by rw [abs_sub_comm]; exact le_abs_self _) hdt).le.trans
                (min_le_right _ _)
            calc hermite5' u / (b - a) ≤ 30 * u ^ 2 / (b - a) :=
                  div_le_div_of_nonneg_right hle1 hba.le
              _ = 30 * (b - t) ^ 2 / (b - a) ^ 3 := by dsimp only [u]; field_simp [hba.ne']
              _ ≤ ε * (b - t) := by
                  rw [div_le_iff₀ (pow_pos hba 3)]; nlinarith [sub_pos.2 htb]
        · have hlin : HasDerivAt (fun t => (t - a) / (b - a)) (1 / (b - a)) r := by
            have h1 := ((hasDerivAt_id' r).sub_const a).div_const (b - a)
            exact h1.congr_deriv (by ring)
          have hcomp := ((hasDerivAt_hermite5' ((r - a) / (b - a))).comp r hlin).div_const (b - a)
          refine (hcomp.congr_of_eventuallyEq ?_).congr_deriv (by
            simp only [radialCutoff'', not_le.2 hra_lt, not_le.2 hrb_lt, ↓reduceIte]
            field_simp [hba.ne'])
          filter_upwards [Ioo_mem_nhds hra_lt hrb_lt] with t ht
          simp [radialCutoff', not_le.2 ht.1, not_le.2 ht.2]

private lemma continuous_radialCutoff'' {a b : ℝ} (hab : a < b) :
    Continuous (radialCutoff'' a b) := by
  have hba : 0 < b - a := sub_pos.2 hab
  have hmid : Continuous (fun r => hermite5'' ((r - a) / (b - a)) / (b - a) ^ 2) := by
    dsimp only [hermite5'']; fun_prop
  rw [continuous_iff_continuousAt]
  intro r
  by_cases hra : r < a
  · exact (continuousAt_const (y := (0 : ℝ))).congr
      (Filter.eventually_of_mem (Iio_mem_nhds hra) fun t ht => by
        have ht' : t < a := ht; simp [radialCutoff'', ht'.le])
  · push Not at hra
    by_cases hrb : b < r
    · exact (continuousAt_const (y := (0 : ℝ))).congr
        (Filter.eventually_of_mem (Ioi_mem_nhds hrb) fun t ht => by
          have ht' : b < t := ht; simp [radialCutoff'', show ¬(t ≤ a) by linarith, ht'.le])
    · push Not at hrb
      rcases eq_or_lt_of_le hra with hra_eq | hra_lt
      · rw [← hra_eq]
        rw [Metric.continuousAt_iff]
        intro ε hε
        have h0 : hermite5'' ((a - a) / (b - a)) / (b - a) ^ 2 = 0 := by simp [hermite5'']
        obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.1 hmid.continuousAt ε hε
        refine ⟨min δ (b - a), lt_min hδ hba, fun t hdt => ?_⟩
        simp only [radialCutoff'', le_refl, ↓reduceIte]
        by_cases hta : t ≤ a
        · simpa [hta] using hε
        · push Not at hta
          have htb : t < b := by
            have h1 : t - a < b - a :=
              (le_abs_self _).trans_lt ((Real.dist_eq t a ▸ hdt).trans_le (min_le_right _ _))
            linarith
          rw [ite_eq_right (not_le.2 hta), ite_eq_right (not_le.2 htb)]
          have := hclose (lt_of_lt_of_le hdt (min_le_left _ _))
          rwa [h0] at this
      · rcases eq_or_lt_of_le hrb with hrb_eq | hrb_lt
        · rw [hrb_eq]
          rw [Metric.continuousAt_iff]
          intro ε hε
          have h0 : hermite5'' ((b - a) / (b - a)) / (b - a) ^ 2 = 0 := by
            simp [hermite5'', div_self hba.ne']
          obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.1 hmid.continuousAt ε hε
          refine ⟨min δ (b - a), lt_min hδ hba, fun t hdt => ?_⟩
          simp only [radialCutoff'', show ¬(b ≤ a) by linarith, le_refl, ↓reduceIte]
          by_cases htb : b ≤ t
          · simpa [show ¬(t ≤ a) by linarith, htb] using hε
          · push Not at htb
            have hta : a < t := by
              have h1 : b - t < b - a := by
                have := (Real.dist_eq t b ▸ hdt).trans_le (min_le_right _ _)
                rw [abs_sub_comm] at this
                exact (le_abs_self _).trans_lt this
              linarith
            rw [ite_eq_right (not_le.2 hta), ite_eq_right (not_le.2 htb)]
            have := hclose (lt_of_lt_of_le hdt (min_le_left _ _))
            rwa [h0] at this
        · exact hmid.continuousAt.congr
            (Filter.eventually_of_mem (Ioo_mem_nhds hra_lt hrb_lt) fun t ht => by
              simp [radialCutoff'', not_le.2 ht.1, not_le.2 ht.2])

omit [CompleteSpace V] in
/-- Smooth `C²` radial cutoff `χ(x) = radialCutoff a b ‖x‖` (`0 < a < b < R`) with explicit `C¹`
gradient `gradχ` vanishing identically on `Metric.closedBall 0 a` and on `{b ≤ ‖x‖}`. -/
private lemma radialCutoff_c2_on_ball {a b R : ℝ} (ha0 : 0 < a) (hab : a < b) :
    let χ : V → ℝ := fun x => radialCutoff a b ‖x‖
    let gradχ : V → V := fun x => (radialCutoff' a b ‖x‖ / ‖x‖) • x
    ContinuousOn χ (Metric.closedBall 0 R) ∧
      (∀ x : V, HasFDerivAt χ (innerSL ℝ (gradχ x)) x) ∧
      (∃ Dgradχ : V → V →L[ℝ] V,
        IsC1VectorFieldOnBall gradχ Dgradχ R ∧
        (∀ x : V, ‖x‖ ≤ a → χ x = 0 ∧ gradχ x = 0 ∧ Dgradχ x = 0) ∧
        (∀ x : V, b ≤ ‖x‖ → χ x = 1 ∧ gradχ x = 0 ∧ Dgradχ x = 0)) := by
  let χ : V → ℝ := fun x => radialCutoff a b ‖x‖
  let gradχ : V → V := fun x => (radialCutoff' a b ‖x‖ / ‖x‖) • x
  have hχ_cont : Continuous χ :=
    (fun r => (hasDerivAt_radialCutoff hab r).continuousAt) |> continuous_iff_continuousAt.2
      |>.comp continuous_norm
  have hχ'_cont : Continuous (radialCutoff' a b) :=
    continuous_iff_continuousAt.2 fun r => (hasDerivAt_radialCutoff' hab r).continuousAt
  have hχ''_cont : Continuous (radialCutoff'' a b) := continuous_radialCutoff'' hab
  have hnorm_deriv : ∀ x : V, 0 < ‖x‖ →
      HasFDerivAt (fun z : V => ‖z‖) (innerSL ℝ (‖x‖⁻¹ • x)) x := fun x hnx => by
    have h1 := (Real.hasDerivAt_sqrt (sq_pos_of_pos hnx).ne').comp_hasFDerivAt x
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    have hfn : ((fun t : ℝ => √t) ∘ fun z : V => ‖z‖ ^ 2) = fun z : V => ‖z‖ := by
      funext z; exact Real.sqrt_sq (norm_nonneg z)
    have hdf : (1 / (2 * √(‖x‖ ^ 2))) • (2 : ℕ) • innerSL ℝ x = innerSL ℝ (‖x‖⁻¹ • x) := by
      rw [Real.sqrt_sq hnx.le, two_smul, smul_add, ← add_smul, map_smul]
      congr 1; field_simp [hnx.ne']; ring
    rwa [hfn, hdf] at h1
  have hχ_d : ∀ x : V, HasFDerivAt χ (innerSL ℝ (gradχ x)) x := by
    intro x
    by_cases hxa : ‖x‖ < a
    · have h0 : gradχ x = 0 := by simp [gradχ, radialCutoff', hxa.le]
      rw [h0, map_zero]
      refine (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq ?_
      filter_upwards [Metric.isOpen_ball (x := (0 : V)) (ε := a) |>.mem_nhds
        (by simpa [Metric.mem_ball, dist_zero_right] using hxa)] with z hz
      have hza : ‖z‖ < a := by simpa [Metric.mem_ball, dist_zero_right] using hz
      simp [χ, radialCutoff, hza.le]
    · push Not at hxa
      have hnx : 0 < ‖x‖ := ha0.trans_le hxa
      have hcomp := (hasDerivAt_radialCutoff hab ‖x‖).comp_hasFDerivAt x (hnorm_deriv x hnx)
      have hdf : radialCutoff' a b ‖x‖ • innerSL ℝ (‖x‖⁻¹ • x) = innerSL ℝ (gradχ x) := by
        dsimp only [gradχ]; rw [div_eq_mul_inv, mul_smul, ← map_smul]
      rwa [hdf] at hcomp
  let f_s : ℝ → ℝ := fun r => radialCutoff' a b r / r
  let f_s' : ℝ → ℝ := fun r => (radialCutoff'' a b r * r - radialCutoff' a b r) / r ^ 2
  have hfs_d : ∀ r : ℝ, 0 < r → HasDerivAt f_s (f_s' r) r := fun r hr => by
    have h1 := (hasDerivAt_radialCutoff' hab r).div (hasDerivAt_id' r) hr.ne'
    exact h1.congr_deriv (by dsimp only [f_s']; ring)
  let Dgradχ : V → V →L[ℝ] V := fun x =>
    f_s ‖x‖ • ContinuousLinearMap.id ℝ V +
      (innerSL ℝ ((f_s' ‖x‖ / ‖x‖) • x)).smulRight x
  have hgradχ_d : ∀ x : V, HasFDerivAt gradχ (Dgradχ x) x := by
    intro x
    by_cases hxa : ‖x‖ < a
    · have hD0 : Dgradχ x = 0 := by
        simp [Dgradχ, f_s, f_s', radialCutoff', radialCutoff'', hxa.le]
      rw [hD0]
      refine (hasFDerivAt_const (0 : V) x).congr_of_eventuallyEq ?_
      filter_upwards [Metric.isOpen_ball (x := (0 : V)) (ε := a) |>.mem_nhds
        (by simpa [Metric.mem_ball, dist_zero_right] using hxa)] with z hz
      have hza : ‖z‖ < a := by simpa [Metric.mem_ball, dist_zero_right] using hz
      simp [gradχ, radialCutoff', hza.le]
    · push Not at hxa
      have hnx : 0 < ‖x‖ := ha0.trans_le hxa
      have hfs_comp : HasFDerivAt (fun z : V => f_s ‖z‖)
          (innerSL ℝ ((f_s' ‖x‖ / ‖x‖) • x)) x := by
        have h1 := (hfs_d ‖x‖ hnx).comp_hasFDerivAt x (hnorm_deriv x hnx)
        have hdf : f_s' ‖x‖ • innerSL ℝ (‖x‖⁻¹ • x) = innerSL ℝ ((f_s' ‖x‖ / ‖x‖) • x) := by
          rw [div_eq_mul_inv, mul_smul, ← map_smul]
        rwa [hdf] at h1
      exact hfs_comp.fun_smul (hasFDerivAt_id x)
  have hfs_c : Continuous (fun x : V => f_s ‖x‖) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hxa : ‖x‖ < a
    · exact (continuousAt_const (y := (0 : ℝ))).congr
        (Filter.eventually_of_mem (Metric.isOpen_ball (x := (0 : V)) (ε := a) |>.mem_nhds
          (by simpa [Metric.mem_ball, dist_zero_right] using hxa)) fun z hz => by
            have hza : ‖z‖ < a := by simpa [Metric.mem_ball, dist_zero_right] using hz
            simp [f_s, radialCutoff', hza.le])
    · push Not at hxa
      exact (hχ'_cont.continuousAt.comp continuous_norm.continuousAt).div
        continuous_norm.continuousAt (ha0.trans_le hxa).ne'
  have hfs'_c : Continuous (fun x : V => (f_s' ‖x‖ / ‖x‖) • x) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hxa : ‖x‖ < a
    · exact (continuousAt_const (y := (0 : V))).congr
        (Filter.eventually_of_mem (Metric.isOpen_ball (x := (0 : V)) (ε := a) |>.mem_nhds
          (by simpa [Metric.mem_ball, dist_zero_right] using hxa)) fun z hz => by
            have hza : ‖z‖ < a := by simpa [Metric.mem_ball, dist_zero_right] using hz
            simp [f_s', radialCutoff', radialCutoff'', hza.le])
    · push Not at hxa
      have hnx : ‖x‖ ≠ 0 := (ha0.trans_le hxa).ne'
      have h1 : ContinuousAt (fun z : V => f_s' ‖z‖) x :=
        (((hχ''_cont.continuousAt.comp continuous_norm.continuousAt).mul
          continuous_norm.continuousAt).sub
          (hχ'_cont.continuousAt.comp continuous_norm.continuousAt)).div
          (continuous_norm.continuousAt.pow 2) (pow_ne_zero 2 hnx)
      exact (h1.div continuous_norm.continuousAt hnx).smul continuousAt_id
  have hD_c : Continuous Dgradχ := by
    refine (hfs_c.smul continuous_const).add ?_
    exact ((ContinuousLinearMap.smulRightL ℝ V V).continuous.comp
      ((innerSL ℝ (E := V)).continuous.comp hfs'_c)).clm_apply continuous_id
  refine ⟨hχ_cont.continuousOn, hχ_d, Dgradχ,
    ⟨fun x _ => (hgradχ_d x).hasFDerivWithinAt,
      (hfs_c.smul continuous_id).continuousOn, hD_c.continuousOn⟩, ?_, ?_⟩
  · intro x hx; refine ⟨by simp [radialCutoff, hx], by simp [radialCutoff', hx],
      by simp [Dgradχ, f_s, f_s', radialCutoff', radialCutoff'', hx]⟩
  · intro x hx
    have hna : ¬(‖x‖ ≤ a) := by linarith
    refine ⟨by simp [radialCutoff, hna, hx], by simp [radialCutoff', hna, hx],
      by simp [Dgradχ, f_s, f_s', radialCutoff', radialCutoff'', hna, hx]⟩

omit [CompleteSpace V] in
/-- Smooth `C¹` extension of an outer-shell potential `u` (defined on `closedBall 0 R \ ball 0 r_in`
with `u|_{S²_R} = 0` and `HasFDerivAt u (innerSL ℝ (B x)) x` on `ball 0 R \ closedBall 0 r_in`) to
ALL of `Metric.closedBall 0 R`, agreeing identically with `u` and `B` on
`Metric.closedBall 0 R \ Metric.ball 0 r_out` (`0 < r_in < r_out < R`)! -/
private lemma outerShell_cutoff_potential_ext {R r_in r_out : ℝ} (hr0 : 0 < r_in)
    (hr_lt : r_in < r_out) (hrR : r_out < R)
    {u : V → ℝ} {B : V → V} {DB : V → V →L[ℝ] V}
    (hB : IsC1VectorFieldOnBall B DB R)
    (hu_c : ContinuousOn u (Metric.closedBall 0 R \ Metric.ball 0 r_in))
    (hu_bdry : ∀ x ∈ Metric.sphere (0 : V) R, u x = 0)
    (hu_d : ∀ x ∈ Metric.ball (0 : V) R \ Metric.closedBall 0 r_in,
      HasFDerivAt u (innerSL ℝ (B x)) x) :
    ∃ (u_ext : V → ℝ) (grad_u : V → V) (Dgrad_u : V → V →L[ℝ] V),
      ContinuousOn u_ext (Metric.closedBall 0 R) ∧
      (∀ x ∈ Metric.sphere (0 : V) R, u_ext x = 0) ∧
      (∀ x ∈ Metric.closedBall (0 : V) R,
        HasFDerivWithinAt u_ext (innerSL ℝ (grad_u x)) (Metric.closedBall 0 R) x) ∧
      IsC1VectorFieldOnBall grad_u Dgrad_u R ∧
      (∀ x ∈ Metric.closedBall (0 : V) R \ Metric.ball 0 r_out,
        u_ext x = u x ∧ grad_u x = B x) := by
  let a : ℝ := (r_in + r_out) / 2
  have ha_gt : r_in < a := by dsimp only [a]; linarith
  have ha_lt : a < r_out := by dsimp only [a]; linarith
  have ha0 : 0 < a := hr0.trans ha_gt
  obtain ⟨hχ_c, hχ_d, Dgradχ, hgradχ_c1, hχ_lo, hχ_hi⟩ :=
    radialCutoff_c2_on_ball (V := V) (R := R) ha0 ha_lt
  let χ : V → ℝ := fun x => radialCutoff a r_out ‖x‖
  let gradχ : V → V := fun x => (radialCutoff' a r_out ‖x‖ / ‖x‖) • x
  let u_ext : V → ℝ := fun x => χ x * u x
  let grad_u : V → V := fun x => χ x • B x + u x • gradχ x
  let Dgrad_u : V → V →L[ℝ] V := fun x =>
    χ x • DB x + (innerSL ℝ (gradχ x)).smulRight (B x) +
      u x • Dgradχ x + (innerSL ℝ (B x)).smulRight (gradχ x)
  have hu_at : ∀ x ∈ Metric.closedBall (0 : V) R, a ≤ ‖x‖ →
      ContinuousWithinAt u (Metric.closedBall 0 R) x := by
    intro x hx hxa
    have hmem : x ∈ Metric.closedBall (0 : V) R \ Metric.ball 0 r_in :=
      ⟨hx, by rw [Metric.mem_ball, dist_zero_right, not_lt]; linarith⟩
    have hopen : (Metric.closedBall (0 : V) r_in)ᶜ ∈ 𝓝 x :=
      Metric.isClosed_closedBall.isOpen_compl.mem_nhds
        (by rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]; linarith)
    refine (hu_c x hmem).mono_of_mem_nhdsWithin ?_
    filter_upwards [nhdsWithin_le_nhds hopen, self_mem_nhdsWithin] with z hz1 hz2
    exact ⟨hz2, fun hb => hz1 (Metric.ball_subset_closedBall hb)⟩
  have hu_ext_c : ContinuousOn u_ext (Metric.closedBall 0 R) := by
    intro x hx
    by_cases hxa : ‖x‖ < a
    · refine (continuousWithinAt_const :
          ContinuousWithinAt (fun _ : V => (0 : ℝ)) (Metric.closedBall 0 R) x).congr_of_eventuallyEq
        ?_ (by simp [u_ext, χ, (hχ_lo x hxa.le).1])
      filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball (x := (0 : V)) (ε := a) |>.mem_nhds
        (by simpa [Metric.mem_ball, dist_zero_right] using hxa))] with z hz
      have hza : ‖z‖ < a := by simpa [Metric.mem_ball, dist_zero_right] using hz
      simp [u_ext, χ, (hχ_lo z hza.le).1]
    · push Not at hxa
      exact (hχ_c x hx).mul (hu_at x hx hxa)
  have hgrad_c : ContinuousOn grad_u (Metric.closedBall 0 R) := by
    intro x hx
    by_cases hxa : ‖x‖ < a
    · refine (continuousWithinAt_const :
          ContinuousWithinAt (fun _ : V => (0 : V)) (Metric.closedBall 0 R) x).congr_of_eventuallyEq
        ?_ (by simp [grad_u, χ, gradχ, (hχ_lo x hxa.le).1, (hχ_lo x hxa.le).2.1])
      filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball (x := (0 : V)) (ε := a) |>.mem_nhds
        (by simpa [Metric.mem_ball, dist_zero_right] using hxa))] with z hz
      have hza : ‖z‖ < a := by simpa [Metric.mem_ball, dist_zero_right] using hz
      simp [grad_u, χ, gradχ, (hχ_lo z hza.le).1, (hχ_lo z hza.le).2.1]
    · push Not at hxa
      exact ((hχ_c x hx).smul (hB.cont_A x hx)).add
        ((hu_at x hx hxa).smul (hgradχ_c1.cont_A x hx))
  have hDgrad_lo : ∀ z : V, ‖z‖ ≤ a → Dgrad_u z = 0 := fun z hz => by
    have h1 : χ z = 0 := (hχ_lo z hz).1
    have h2 : gradχ z = 0 := (hχ_lo z hz).2.1
    have h3 : Dgradχ z = 0 := (hχ_lo z hz).2.2
    dsimp only [Dgrad_u]; rw [h1, h2, h3]; simp
  have hDgrad_hi : ∀ z : V, r_out ≤ ‖z‖ → Dgrad_u z = DB z := fun z hz => by
    have h1 : χ z = 1 := (hχ_hi z hz).1
    have h2 : gradχ z = 0 := (hχ_hi z hz).2.1
    have h3 : Dgradχ z = 0 := (hχ_hi z hz).2.2
    dsimp only [Dgrad_u]; rw [h1, h2, h3]; simp
  have hDgrad_c : ContinuousOn Dgrad_u (Metric.closedBall 0 R) := by
    intro x hx
    by_cases hxa : ‖x‖ < a
    · refine (continuousWithinAt_const :
          ContinuousWithinAt (fun _ : V => (0 : V →L[ℝ] V)) (Metric.closedBall 0 R) x
        ).congr_of_eventuallyEq ?_ (hDgrad_lo x hxa.le)
      filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball (x := (0 : V)) (ε := a) |>.mem_nhds
        (by simpa [Metric.mem_ball, dist_zero_right] using hxa))] with z hz
      have hza : ‖z‖ < a := by simpa [Metric.mem_ball, dist_zero_right] using hz
      exact hDgrad_lo z hza.le
    · push Not at hxa
      have h1 : ContinuousWithinAt (fun z => χ z • DB z) (Metric.closedBall 0 R) x :=
        (hχ_c x hx).smul (hB.cont_DA x hx)
      have h2 : ContinuousWithinAt (fun z => (innerSL ℝ (gradχ z)).smulRight (B z))
          (Metric.closedBall 0 R) x :=
        (((ContinuousLinearMap.smulRightL ℝ V V).continuous.comp_continuousOn
          ((innerSL ℝ (E := V)).continuous.comp_continuousOn hgradχ_c1.cont_A)).clm_apply
          hB.cont_A) x hx
      have h3 : ContinuousWithinAt (fun z => u z • Dgradχ z) (Metric.closedBall 0 R) x :=
        (hu_at x hx hxa).smul (hgradχ_c1.cont_DA x hx)
      have h4 : ContinuousWithinAt (fun z => (innerSL ℝ (B z)).smulRight (gradχ z))
          (Metric.closedBall 0 R) x :=
        (((ContinuousLinearMap.smulRightL ℝ V V).continuous.comp_continuousOn
          ((innerSL ℝ (E := V)).continuous.comp_continuousOn hB.cont_A)).clm_apply
          hgradχ_c1.cont_A) x hx
      exact ((h1.add h2).add h3).add h4
  have hu_ext_d_ball : ∀ x ∈ Metric.ball (0 : V) R,
      HasFDerivAt u_ext (innerSL ℝ (grad_u x)) x := by
    intro x hx
    by_cases hxa : ‖x‖ < a
    · have h0 : grad_u x = 0 := by
        simp [grad_u, χ, gradχ, (hχ_lo x hxa.le).1, (hχ_lo x hxa.le).2.1]
      rw [h0, map_zero]
      refine (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq ?_
      filter_upwards [Metric.isOpen_ball (x := (0 : V)) (ε := a) |>.mem_nhds
        (by simpa [Metric.mem_ball, dist_zero_right] using hxa)] with z hz
      have hza : ‖z‖ < a := by simpa [Metric.mem_ball, dist_zero_right] using hz
      simp [u_ext, χ, (hχ_lo z hza.le).1]
    · push Not at hxa
      have hx_sh : x ∈ Metric.ball (0 : V) R \ Metric.closedBall 0 r_in :=
        ⟨hx, by rw [Metric.mem_closedBall, dist_zero_right, not_le]; linarith⟩
      have hm := (hχ_d x).fun_mul (hu_d x hx_sh)
      have hdf : radialCutoff a r_out ‖x‖ • innerSL ℝ (B x) +
          u x • innerSL ℝ ((radialCutoff' a r_out ‖x‖ / ‖x‖) • x) = innerSL ℝ (grad_u x) := by
        dsimp only [grad_u, χ, gradχ]; rw [← map_smul, ← map_smul, ← map_add]
      rwa [hdf] at hm
  have hgrad_d : ∀ x ∈ Metric.closedBall (0 : V) R,
      HasFDerivWithinAt grad_u (Dgrad_u x) (Metric.closedBall 0 R) x := by
    intro x hx
    by_cases hxa : ‖x‖ < a
    · rw [hDgrad_lo x hxa.le]
      refine (hasFDerivAt_const (0 : V) x).hasFDerivWithinAt.congr_of_eventuallyEq ?_
        (by simp [grad_u, χ, gradχ, (hχ_lo x hxa.le).1, (hχ_lo x hxa.le).2.1])
      filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball (x := (0 : V)) (ε := a) |>.mem_nhds
        (by simpa [Metric.mem_ball, dist_zero_right] using hxa))] with z hz
      have hza : ‖z‖ < a := by simpa [Metric.mem_ball, dist_zero_right] using hz
      simp [grad_u, χ, gradχ, (hχ_lo z hza.le).1, (hχ_lo z hza.le).2.1]
    · push Not at hxa
      by_cases hxR : ‖x‖ < R
      · have hx_sh : x ∈ Metric.ball (0 : V) R \ Metric.closedBall 0 r_in :=
          ⟨by rw [Metric.mem_ball, dist_zero_right]; exact hxR,
            by rw [Metric.mem_closedBall, dist_zero_right, not_le]; linarith⟩
        have h1 := (hχ_d x).hasFDerivWithinAt.fun_smul (hB.hasFDeriv x hx)
        have h2 := (hu_d x hx_sh).hasFDerivWithinAt.fun_smul (hgradχ_c1.hasFDeriv x hx)
        have hsum := h1.fun_add h2
        convert hsum using 1
        dsimp only [Dgrad_u]; abel
      · push Not at hxR
        have hx_out : r_out < ‖x‖ := hrR.trans_le hxR
        rw [hDgrad_hi x hx_out.le]
        refine (hB.hasFDeriv x hx).congr_of_eventuallyEq ?_
          (by simp [grad_u, χ, gradχ, (hχ_hi x hx_out.le).1, (hχ_hi x hx_out.le).2.1])
        have hopen : (Metric.closedBall (0 : V) r_out)ᶜ ∈ 𝓝 x :=
          Metric.isClosed_closedBall.isOpen_compl.mem_nhds
            (by
              rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
              exact hx_out)
        filter_upwards [nhdsWithin_le_nhds hopen] with z hz
        have hzo : r_out < ‖z‖ := by
          simpa [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] using hz
        simp [grad_u, χ, gradχ, (hχ_hi z hzo.le).1, (hχ_hi z hzo.le).2.1]
  refine ⟨u_ext, grad_u, Dgrad_u, hu_ext_c, ?_,
    hasFDerivWithinAt_closedBall_of_ball hu_ext_c hgrad_c hu_ext_d_ball,
    ⟨hgrad_d, hgrad_c, hDgrad_c⟩, ?_⟩
  · intro x hx
    simp [u_ext, hu_bdry x hx]
  · intro x hx
    have hxo : r_out ≤ ‖x‖ := by
      have := hx.2; rwa [Metric.mem_ball, dist_zero_right, not_lt] at this
    exact ⟨by simp [u_ext, χ, (hχ_hi x hxo).1],
      by simp [grad_u, χ, gradχ, (hχ_hi x hxo).1, (hχ_hi x hxo).2.1]⟩

omit [CompleteSpace V] in
/-- **Exact interior-cloaking sharpness converse for curved non-abelian parallel transport:**
Any strictly upper-triangular `(A₁, Φ₁)` and `(A₂, Φ₂)` agreeing on the outer shell
`Metric.closedBall 0 R \ Metric.ball 0 r₀` (completely arbitrary inside `Metric.ball 0 r₀`!)
produce **identically equal nonlinear non-abelian parallel-transport scattering matrices**
`unipotentParallelTransport n A₁ Φ₁ c 1 = unipotentParallelTransport n A₂ Φ₂ c 1` along EVERY
outer-shell curve avoiding `Metric.closedBall 0 r₀`. -/
theorem outerShell_nonAbelian_cloaking_converse {N : ℕ} {n : ℝ → ℝ} {R r₀ : ℝ} {x y : V}
    {A₁ A₂ : Fin N → Fin N → V → V} {Φ₁ Φ₂ : Fin N → Fin N → V → ℝ}
    (hA_eq : ∀ z ∈ Metric.closedBall (0 : V) R \ Metric.ball 0 r₀,
      ∀ i j : Fin N, A₁ i j z = A₂ i j z)
    (hΦ_eq : ∀ z ∈ Metric.closedBall (0 : V) R \ Metric.ball 0 r₀,
      ∀ i j : Fin N, Φ₁ i j z = Φ₂ i j z)
    (c : AdmissibleRadialCurve R x y) (hAvoid : ∀ t ∈ Icc (0 : ℝ) 1, r₀ < ‖c.γ t‖) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      unipotentParallelTransport n A₁ Φ₁ c t = unipotentParallelTransport n A₂ Φ₂ c t := by
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, c.γ s ∈ Metric.closedBall (0 : V) R \ Metric.ball 0 r₀ :=
    fun s hs => ⟨Metric.mem_closedBall.2 (by rw [dist_zero_right]; exact c.in_ball s hs),
      by rw [Metric.mem_ball, dist_zero_right, not_lt]; exact (hAvoid s hs).le⟩
  have hpic : ∀ k : ℕ, ∀ t ∈ Icc (0 : ℝ) 1,
      unipotentPicard n A₁ Φ₁ c k t = unipotentPicard n A₂ Φ₂ c k t := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro t ht; ext i j
      simp only [unipotentPicard, Matrix.of_apply]; congr 1
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le ht.1] at hs
      have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
      rw [ih s hsI]
      have hM : connHiggsMatrix n A₁ Φ₁ c.γ c.γ' s = connHiggsMatrix n A₂ Φ₂ c.γ c.γ' s := by
        ext a b; simp [connHiggsMatrix, hA_eq (c.γ s) (hmem s hsI) a b,
          hΦ_eq (c.γ s) (hmem s hsI) a b]
      rw [hM]
  exact hpic N

/-- **Local outer-shell 3D arbitrary-amplitude (NO smallness!) nonlinear unipotent `U_N(ℝ)`
non-abelian connection & Higgs gauge equivalence:**
For ANY `0 < r₀ < r₁ < R`, ANY matrix dimension `N : ℕ`, ANY `C²` simple Herglotz radial index `n`
on `[0, R]`, and ANY two `C¹` strictly upper-triangular matrix connections `A₁, A₂` and outer-shell
continuous Higgs fields `Φ₁, Φ₂` (arbitrary amplitude, unrestricted inside `Metric.ball 0 r₀`!),
if their nonlinear boundary-to-boundary parallel-transport scattering matrices coincide along every
minimizing `C¹` curve avoiding `Metric.closedBall 0 r₀`, then there exists a **global `C¹`
unipotent gauge `G : E3 → U_N(ℝ)` on `Metric.closedBall 0 R`** with `G|_{S²_R} = 1` achieving
`A₂ = G⁻¹ dG + G⁻¹ A₁ G` and `Φ₂ = G⁻¹ Φ₁ G` everywhere on
`Metric.closedBall 0 R \ Metric.ball 0 r₁`! -/
theorem curved_herglotz_outerShell_nonlinear_unipotent_nonAbelian_rigidity_3D {N : ℕ} {n : ℝ → ℝ}
    {R r₀ : ℝ}
    {A₁ A₂ : Fin N → Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {DA₁ DA₂ : Fin N → Fin N → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    {Φ₁ Φ₂ : Fin N → Fin N → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hR : 0 < R) (hr₀0 : 0 < r₀) (hH : IsC2SimpleHerglotzRadial n R)
    (hA₁ : ∀ i j : Fin N, IsC1VectorFieldOnBall (A₁ i j) (DA₁ i j) R)
    (hA₂ : ∀ i j : Fin N, IsC1VectorFieldOnBall (A₂ i j) (DA₂ i j) R)
    (hΦ₁ : ∀ i j : Fin N, ContinuousOn (Φ₁ i j) (Metric.closedBall 0 R \ Metric.ball 0 r₀))
    (hΦ₂ : ∀ i j : Fin N, ContinuousOn (Φ₂ i j) (Metric.closedBall 0 R \ Metric.ball 0 r₀))
    (hsu₁ : IsStrictlyUpperTriangularField A₁ Φ₁ (Metric.closedBall 0 R \ Metric.ball 0 r₀))
    (hsu₂ : IsStrictlyUpperTriangularField A₂ Φ₂ (Metric.closedBall 0 R \ Metric.ball 0 r₀))
    (hsuA₁ : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ i j : Fin N, j.val ≤ i.val → A₁ i j x = 0)
    (hscat : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen n c.γ c.γ' = radialBdryDist n R x y →
        (∀ t ∈ Icc (0 : ℝ) 1, r₀ < ‖c.γ t‖) →
        unipotentParallelTransport n A₁ Φ₁ c 1 = unipotentParallelTransport n A₂ Φ₂ c 1) :
    ∀ r₁ : ℝ, r₀ < r₁ → r₁ < R →
      ∃ (G : EuclideanSpace ℝ (Fin 3) → Matrix (Fin N) (Fin N) ℝ)
        (gradG : Fin N → Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
        (DgradG : Fin N → Fin N → EuclideanSpace ℝ (Fin 3) →
          EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)),
        IsC1UnipotentGaugeOnBall G gradG DgradG R ∧
        (∀ i j : Fin N,
          ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.ball 0 r₁,
            gaugeTransformConn G (fun z => unipotentInv (G z)) gradG A₁ i j x = A₂ i j x) ∧
        (∀ i j : Fin N,
          ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ Metric.ball 0 r₁,
            gaugeTransformHiggs G (fun z => unipotentInv (G z)) Φ₁ i j x = Φ₂ i j x) := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  intro r₁ hr₀₁ hr₁R
  let r_step : ℕ → ℝ := fun d => r₀ + ((d + 1 : ℕ) : ℝ) / ((N + 2 : ℕ) : ℝ) * (r₁ - r₀)
  have hr_step_gt : ∀ d : ℕ, r₀ < r_step d := fun d => by
    dsimp only [r_step]
    have h1 : 0 < ((d + 1 : ℕ) : ℝ) / ((N + 2 : ℕ) : ℝ) * (r₁ - r₀) := by positivity
    linarith
  have hr_step_pos : ∀ d : ℕ, 0 < r_step d := fun d => hr₀0.trans (hr_step_gt d)
  have hr_step_lt : ∀ d : ℕ, r_step d < r_step (d + 1) := fun d => by
    dsimp only [r_step]
    have hN2 : (0 : ℝ) < ((N + 2 : ℕ) : ℝ) := by positivity
    have h1 : ((d + 1 : ℕ) : ℝ) / ((N + 2 : ℕ) : ℝ) < ((d + 2 : ℕ) : ℝ) / ((N + 2 : ℕ) : ℝ) := by
      rw [div_lt_div_iff_of_pos_right hN2]; push_cast; linarith
    nlinarith [sub_pos.2 hr₀₁]
  have hr_step_lt_r1 : ∀ d : ℕ, d ≤ N → r_step d < r₁ := fun d hd => by
    dsimp only [r_step]
    have hN2 : (0 : ℝ) < ((N + 2 : ℕ) : ℝ) := by positivity
    have hdN : ((d + 1 : ℕ) : ℝ) < ((N + 2 : ℕ) : ℝ) := by
      exact_mod_cast (show d + 1 < N + 2 by omega)
    have hfrac : ((d + 1 : ℕ) : ℝ) / ((N + 2 : ℕ) : ℝ) < 1 := (div_lt_one hN2).2 hdN
    nlinarith [sub_pos.2 hr₀₁]
  -- Smoothly extend `Φ₁` into `closedBall 0 R` agreeing identically with `Φ₁` for `‖x‖ ≥ r_step 0`!
  let a₀ : ℝ := (r₀ + r_step 0) / 2
  have ha₀_gt : r₀ < a₀ := by dsimp only [a₀]; linarith [hr_step_gt 0]
  have ha₀_lt : a₀ < r_step 0 := by dsimp only [a₀]; linarith [hr_step_gt 0]
  have ha₀_pos : 0 < a₀ := hr₀0.trans ha₀_gt
  obtain ⟨hχ₀_c, -, _, -, hχ₀_lo, hχ₀_hi⟩ :=
    radialCutoff_c2_on_ball (V := E3) (R := R) ha₀_pos ha₀_lt
  let χ₀ : E3 → ℝ := fun x => radialCutoff a₀ (r_step 0) ‖x‖
  let Φ₁_ext : Fin N → Fin N → E3 → ℝ := fun i j x => χ₀ x * Φ₁ i j x
  have hΦ₁_ext_c : ∀ i j : Fin N, ContinuousOn (Φ₁_ext i j) (Metric.closedBall 0 R) := by
    intro i j x hx
    by_cases hxa : ‖x‖ < a₀
    · refine (continuousWithinAt_const :
          ContinuousWithinAt (fun _ : E3 => (0 : ℝ)) (Metric.closedBall 0 R) x
        ).congr_of_eventuallyEq ?_ (by simp [Φ₁_ext, χ₀, (hχ₀_lo x hxa.le).1])
      filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball (x := (0 : E3)) (ε := a₀) |>.mem_nhds
        (by simpa [Metric.mem_ball, dist_zero_right] using hxa))] with z hz
      have hza : ‖z‖ < a₀ := by simpa [Metric.mem_ball, dist_zero_right] using hz
      simp [Φ₁_ext, χ₀, (hχ₀_lo z hza.le).1]
    · push Not at hxa
      have hmem : x ∈ Metric.closedBall (0 : E3) R \ Metric.ball 0 r₀ :=
        ⟨hx, by rw [Metric.mem_ball, dist_zero_right, not_lt]; linarith⟩
      have hopen : (Metric.closedBall (0 : E3) r₀)ᶜ ∈ 𝓝 x :=
        Metric.isClosed_closedBall.isOpen_compl.mem_nhds
          (by rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]; linarith)
      have hΦat : ContinuousWithinAt (Φ₁ i j) (Metric.closedBall 0 R) x := by
        refine (hΦ₁ i j x hmem).mono_of_mem_nhdsWithin ?_
        filter_upwards [nhdsWithin_le_nhds hopen, self_mem_nhdsWithin] with z hz1 hz2
        exact ⟨hz2, fun hb => hz1 (Metric.ball_subset_closedBall hb)⟩
      exact (hχ₀_c x hx).mul hΦat
  have hsu₁_ext : IsStrictlyUpperTriangularField A₁ Φ₁_ext (Metric.closedBall 0 R) := by
    intro x hx i j hij
    refine ⟨hsuA₁ x hx i j hij, ?_⟩
    by_cases hxa : ‖x‖ ≤ a₀
    · simp [Φ₁_ext, χ₀, (hχ₀_lo x hxa).1]
    · push Not at hxa
      have hx0 : x ∈ Metric.closedBall (0 : E3) R \ Metric.ball 0 r₀ :=
        ⟨hx, by rw [Metric.mem_ball, dist_zero_right, not_lt]; linarith⟩
      simp [Φ₁_ext, (hsu₁ x hx0 i j hij).2]
  -- Superdiagonal induction on `d ≤ N` matching on `closedBall 0 R \ ball 0 (r_step d)`!
  have hind : ∀ d : ℕ, d ≤ N →
      ∃ (G : E3 → Matrix (Fin N) (Fin N) ℝ)
        (gradG : Fin N → Fin N → E3 → E3) (DgradG : Fin N → Fin N → E3 → E3 →L[ℝ] E3),
        IsC1UnipotentGaugeOnBall G gradG DgradG R ∧
        (∀ x ∈ Metric.closedBall (0 : E3) R \ Metric.ball 0 (r_step d),
          ∀ i j : Fin N, j.val < i.val + d →
            gaugeTransformConn G (fun z => unipotentInv (G z)) gradG A₁ i j x = A₂ i j x ∧
            gaugeTransformHiggs G (fun z => unipotentInv (G z)) Φ₁ i j x = Φ₂ i j x) := by
    intro d
    induction d with
    | zero =>
      intro _
      refine ⟨fun _ => 1, fun _ _ _ => 0, fun _ _ _ => 0, isC1UnipotentGauge_one,
        fun x hx i j hij => ?_⟩
      have hx0 : x ∈ Metric.closedBall (0 : E3) R \ Metric.ball 0 r₀ :=
        ⟨hx.1, fun hb => hx.2 (Metric.ball_subset_ball (hr_step_gt 0).le hb)⟩
      obtain ⟨hA10, hΦ10⟩ := hsu₁ x hx0 i j (by omega)
      obtain ⟨hA20, hΦ20⟩ := hsu₂ x hx0 i j (by omega)
      constructor
      · dsimp only [gaugeTransformConn]
        rw [unipotentInv_one, Finset.sum_eq_single i]
        · rw [Matrix.one_apply_eq, one_smul, zero_add, Finset.sum_eq_single j]
          · rw [Matrix.one_apply_eq, one_smul, hA10, hA20]
          · intro l _ hlj; rw [Matrix.one_apply, ite_eq_right hlj, zero_smul]
          · intro hj; exact (hj (Finset.mem_univ j)).elim
        · intro k _ hki; rw [Matrix.one_apply, ite_eq_right (Ne.symm hki), zero_smul]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      · dsimp only [gaugeTransformHiggs]
        rw [unipotentInv_one, Finset.sum_eq_single i]
        · simp_rw [Matrix.one_apply_eq, one_mul]
          rw [Finset.sum_eq_single j]
          · rw [Matrix.one_apply_eq, mul_one, hΦ10, hΦ20]
          · intro l _ hlj; rw [Matrix.one_apply, ite_eq_right hlj, mul_zero]
          · intro hj; exact (hj (Finset.mem_univ j)).elim
        · intro k _ hki
          exact Finset.sum_eq_zero fun l _ => by
            rw [Matrix.one_apply, ite_eq_right (Ne.symm hki), zero_mul, zero_mul]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
    | succ d ih =>
      intro hdN
      obtain ⟨G, gradG, DgradG, hG, hagree⟩ := ih (Nat.le_of_succ_le hdN)
      let Ginv : E3 → Matrix (Fin N) (Fin N) ℝ := fun z => unipotentInv (G z)
      let A' := gaugeTransformConn G Ginv gradG A₁
      let Φ' := gaugeTransformHiggs G Ginv Φ₁
      obtain ⟨hA'_c1_ex, hΦ'ext_c, hsu'_ext, hinv_scat_ext⟩ :=
        unipotent_gauge_preserves_and_invariance hH.simple.cont hA₁ hΦ₁_ext_c hsu₁_ext hG
      have hr0_le_rd : r_step 0 ≤ r_step d := by
        dsimp only [r_step]
        have hN2 : (0 : ℝ) < ((N + 2 : ℕ) : ℝ) := by positivity
        have h1 : ((0 + 1 : ℕ) : ℝ) / ((N + 2 : ℕ) : ℝ) ≤
            ((d + 1 : ℕ) : ℝ) / ((N + 2 : ℕ) : ℝ) := by
          rw [div_le_div_iff_of_pos_right hN2]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le d)
        nlinarith [sub_nonneg.2 hr₀₁.le]
      have hΦ'_eq_ext : ∀ i j : Fin N,
          ∀ x ∈ Metric.closedBall (0 : E3) R \ Metric.ball 0 (r_step d),
          Φ' i j x = gaugeTransformHiggs G Ginv Φ₁_ext i j x := by
        intro i j x hx
        have hxrd : r_step 0 ≤ ‖x‖ := hr0_le_rd.trans (by
          have := hx.2; rwa [Metric.mem_ball, dist_zero_right, not_lt] at this)
        dsimp only [Φ', gaugeTransformHiggs, Φ₁_ext, χ₀]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        have h1 : radialCutoff a₀ (r_step 0) ‖x‖ = 1 := (hχ₀_hi x hxrd).1
        rw [h1, one_mul]
      have hsu'_rd : IsStrictlyUpperTriangularField A' Φ'
          (Metric.closedBall 0 R \ Metric.ball 0 (r_step d)) := by
        intro x hx i j hij; rw [hΦ'_eq_ext i j x hx]; exact hsu'_ext x hx.1 i j hij
      cases d with
      | zero =>
        refine ⟨G, gradG, DgradG, hG, fun x hx i j hij => ?_⟩
        have hx_rd : x ∈ Metric.closedBall (0 : E3) R \ Metric.ball 0 (r_step 0) :=
          ⟨hx.1, fun hb => hx.2 (Metric.ball_subset_ball (hr_step_lt 0).le hb)⟩
        have hx0 : x ∈ Metric.closedBall (0 : E3) R \ Metric.ball 0 r₀ :=
          ⟨hx.1, fun hb => hx_rd.2 (Metric.ball_subset_ball (hr_step_gt 0).le hb)⟩
        obtain ⟨h1, h2⟩ := hsu'_rd x hx_rd i j (by omega)
        obtain ⟨h3, h4⟩ := hsu₂ x hx0 i j (by omega)
        exact ⟨h1.trans h3.symm, h2.trans h4.symm⟩
      | succ d' =>
        set d1 := d' + 1
        have hd1 : 1 ≤ d1 := Nat.succ_le_succ (Nat.zero_le d')
        have hrd1_R : r_step d1 < R := (hr_step_lt_r1 d1 (Nat.le_of_succ_le hdN)).trans hr₁R
        have hrd2_R : r_step (d1 + 1) < R := (hr_step_lt_r1 (d1 + 1) hdN).trans hr₁R
        choose DA' hDA' using hA'_c1_ex
        have hΦ'_c_rd : ∀ i j : Fin N,
            ContinuousOn (Φ' i j) (Metric.closedBall 0 R \ Metric.ball 0 (r_step d1)) := fun i j =>
          ((hΦ'ext_c i j).mono sdiff_subset).congr fun x hx => hΦ'_eq_ext i j x hx
        have hΦ₂_c_rd : ∀ i j : Fin N,
            ContinuousOn (Φ₂ i j) (Metric.closedBall 0 R \ Metric.ball 0 (r_step d1)) := fun i j =>
          (hΦ₂ i j).mono fun x hx =>
            ⟨hx.1, fun hb => hx.2 (Metric.ball_subset_ball (hr_step_gt d1).le hb)⟩
        -- Extract outer-shell potential on `closedBall 0 R \ ball 0 (r_step d1)`
        have hdop_d1 : ∀ i j : Fin N, j.val = i.val + d1 →
            (∀ x ∈ Metric.closedBall (0 : E3) R \ Metric.ball 0 (r_step d1), Φ' i j x = Φ₂ i j x) ∧
            (∃ u : E3 → ℝ, ContinuousOn u (Metric.closedBall 0 R \ Metric.ball 0 (r_step d1)) ∧
              (∀ x ∈ Metric.sphere (0 : E3) R, u x = 0) ∧
              (∀ x ∈ Metric.ball (0 : E3) R \ Metric.closedBall 0 (r_step d1),
                HasFDerivAt u (innerSL ℝ (A' i j x - A₂ i j x)) x)) := by
          intro i j hij
          have hAdiff : IsC1VectorFieldOnBall (fun z => A' i j z - A₂ i j z)
              (fun z => DA' i j z - DA₂ i j z) R :=
            ⟨fun z hz => ((hDA' i j).hasFDeriv z hz).fun_sub ((hA₂ i j).hasFDeriv z hz),
              (hDA' i j).cont_A.sub (hA₂ i j).cont_A, (hDA' i j).cont_DA.sub (hA₂ i j).cont_DA⟩
          have hres := curved_herglotz_outerShell_joint_doppler_xray_rigidity_3D hR
            (hr_step_pos d1) hrd1_R hH ((hΦ'_c_rd i j).sub (hΦ₂_c_rd i j)) hAdiff ?_
          · exact ⟨fun x hx => sub_eq_zero.1 (hres.1 x hx), hres.2.1⟩
          · intro x hx y hy c hmin hAvoid
            have hAvoid0 : ∀ t ∈ Icc (0 : ℝ) 1, r₀ < ‖c.γ t‖ :=
              fun t ht => (hr_step_gt d1).trans (hAvoid t ht)
            have hγ_c : ContinuousOn c.γ (Icc 0 1) :=
              fun t ht => (c.hasDeriv t ht).continuousWithinAt
            have hγ_ball : MapsTo c.γ (Icc 0 1) (Metric.closedBall 0 R) := fun t ht =>
              Metric.mem_closedBall.2 (by rw [dist_zero_right]; exact c.in_ball t ht)
            have hγ_sh : MapsTo c.γ (Icc 0 1) (Metric.closedBall 0 R \ Metric.ball 0 (r_step d1)) :=
              fun t ht => ⟨hγ_ball ht,
                by rw [Metric.mem_ball, dist_zero_right, not_lt]; exact (hAvoid t ht).le⟩
            have hnγ_c : ContinuousOn (fun t => n ‖c.γ t‖) (Icc 0 1) :=
              hH.simple.cont.comp hγ_c.norm fun t ht => ⟨norm_nonneg _, c.in_ball t ht⟩
            have hU_congr_1 : unipotentParallelTransport n A₁ Φ₁_ext c 1 =
                unipotentParallelTransport n A₁ Φ₁ c 1 :=
              outerShell_nonAbelian_cloaking_converse (r₀ := r_step d1) (fun _ _ _ _ => rfl)
                (fun z hz a b => by
                  have hzd : r_step 0 ≤ ‖z‖ := hr0_le_rd.trans (by
                    have := hz.2; rwa [Metric.mem_ball, dist_zero_right, not_lt] at this)
                  simp [Φ₁_ext, χ₀, (hχ₀_hi z hzd).1])
                c hAvoid 1 ⟨zero_le_one, le_rfl⟩
            have hU'_congr :
                unipotentParallelTransport n A' (gaugeTransformHiggs G Ginv Φ₁_ext) c 1 =
                unipotentParallelTransport n A' Φ' c 1 :=
              outerShell_nonAbelian_cloaking_converse (r₀ := r_step d1) (fun _ _ _ _ => rfl)
                (fun z hz a b => (hΦ'_eq_ext a b z hz).symm) c hAvoid 1 ⟨zero_le_one, le_rfl⟩
            have hU'_eq_U₂ : unipotentParallelTransport n A' Φ' c 1 =
                unipotentParallelTransport n A₂ Φ₂ c 1 := by
              rw [← hU'_congr, hinv_scat_ext x hx y hy c, hU_congr_1]
              exact hscat x hx y hy c hmin hAvoid0
            have hM'_c : ∀ a b : Fin N,
                ContinuousOn (fun t => connHiggsMatrix n A' Φ' c.γ c.γ' t a b) (Icc 0 1) :=
              fun a b =>
                (ContinuousOn.inner (𝕜 := ℝ) ((hDA' a b).cont_A.comp hγ_c hγ_ball) c.cont_deriv).add
                  ((((hΦ'_c_rd a b).comp hγ_c hγ_sh).mul hnγ_c).mul c.cont_deriv.norm)
            have hM₂_c : ∀ a b : Fin N,
                ContinuousOn (fun t => connHiggsMatrix n A₂ Φ₂ c.γ c.γ' t a b) (Icc 0 1) :=
              fun a b =>
                (ContinuousOn.inner (𝕜 := ℝ) ((hA₂ a b).cont_A.comp hγ_c hγ_ball) c.cont_deriv).add
                  ((((hΦ₂_c_rd a b).comp hγ_c hγ_sh).mul hnγ_c).mul c.cont_deriv.norm)
            have hM'_u : ∀ t ∈ Icc (0 : ℝ) 1,
                IsStrictlyUpperTriangular (connHiggsMatrix n A' Φ' c.γ c.γ' t) :=
              fun t ht a b hab => by
                obtain ⟨h1, h2⟩ := hsu'_rd (c.γ t) (hγ_sh ht) a b hab
                simp only [connHiggsMatrix, Matrix.of_apply, h1, h2, inner_zero_left,
                  zero_mul, add_zero]
            have hM₂_u : ∀ t ∈ Icc (0 : ℝ) 1,
                IsStrictlyUpperTriangular (connHiggsMatrix n A₂ Φ₂ c.γ c.γ' t) :=
              fun t ht a b hab => by
                have hsh0 : c.γ t ∈ Metric.closedBall (0 : E3) R \ Metric.ball 0 r₀ :=
                  ⟨hγ_ball ht,
                    fun hb => (hγ_sh ht).2 (Metric.ball_subset_ball (hr_step_gt d1).le hb)⟩
                obtain ⟨h1, h2⟩ := hsu₂ (c.γ t) hsh0 a b hab
                simp only [connHiggsMatrix, Matrix.of_apply, h1, h2, inner_zero_left,
                  zero_mul, add_zero]
            obtain ⟨hU'_sol, hU'_u⟩ := unipotentParallelTransport_isSol hM'_c hM'_u
            obtain ⟨hU₂_sol, hU₂_u⟩ := unipotentParallelTransport_isSol hM₂_c hM₂_u
            let U' := unipotentParallelTransport n A' Φ' c
            let W' : ℝ → Matrix (Fin N) (Fin N) ℝ := fun t => unipotentInv (U' t)
            let U₂ := unipotentParallelTransport n A₂ Φ₂ c
            have hW'_c : ∀ a b : Fin N, ContinuousOn (fun t => W' t a b) (Icc 0 1) := by
              have hpow_c : ∀ k : ℕ, ∀ a b : Fin N,
                  ContinuousOn (fun t => ((1 - U' t) ^ k) a b) (Icc 0 1) := by
                intro k
                induction k with
                | zero => intro _ _; exact continuousOn_const
                | succ k ihk =>
                  intro a b
                  have hsub : ∀ p q : Fin N,
                      ContinuousOn (fun t => (1 - U' t) p q) (Icc 0 1) := fun p q =>
                    ((continuousOn_const (c := (1 : Matrix (Fin N) (Fin N) ℝ) p q)).sub
                      (hU'_sol.1 p q)).congr fun t _ => (Matrix.sub_apply _ _ p q).symm
                  exact (continuousOn_matrix_mul ihk hsub a b).congr
                    fun t _ => by simp [pow_succ]
              intro a b
              exact (continuousOn_finsetSum (Finset.range N) fun k _ => hpow_c k a b).congr
                fun t _ => by simp [W', unipotentInv, Matrix.sum_apply]
            have hW'_diff : ∀ a b : Fin N, ∀ t ∈ Ioo (0 : ℝ) 1,
                DifferentiableAt ℝ (fun s => W' s a b) t := by
              have hpow_d : ∀ k : ℕ, ∀ a b : Fin N, ∀ t ∈ Ioo (0 : ℝ) 1,
                  DifferentiableAt ℝ (fun s => ((1 - U' s) ^ k) a b) t := by
                intro k
                induction k with
                | zero => intro _ _ _ _; exact differentiableAt_const _
                | succ k ihk =>
                  intro a b t ht
                  have h1 : DifferentiableAt ℝ
                      (fun s => ∑ m : Fin N, ((1 - U' s) ^ k) a m * (1 - U' s) m b) t :=
                    DifferentiableAt.fun_sum fun m _ =>
                      (ihk a m t ht).mul
                        ((differentiableAt_const _).sub (hU'_sol.2.1 m b t ht).differentiableAt)
                  exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
                    simp [pow_succ, Matrix.mul_apply])
              intro a b t ht
              have h1 : DifferentiableAt ℝ
                  (fun s => ∑ k ∈ Finset.range N, ((1 - U' s) ^ k) a b) t :=
                DifferentiableAt.fun_sum fun k _ => hpow_d k a b t ht
              exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
                simp [W', unipotentInv, Matrix.sum_apply])
            have hid := nonAbelian_pseudolinearization_identity hU'_sol hU₂_sol hW'_c
              (fun t ht => ⟨unipotentInv_mul (hU'_u t ht), mul_unipotentInv (hU'_u t ht)⟩)
              hW'_diff hM'_c hM₂_c i j
            rw [← hU'_eq_U₂] at hid
            have hW1U1 : W' 1 * unipotentParallelTransport n A' Φ' c 1 = 1 :=
              unipotentInv_mul (hU'_u 1 ⟨zero_le_one, le_rfl⟩)
            rw [hW1U1, sub_self, Matrix.zero_apply] at hid
            have hcoll : ∀ t ∈ Icc (0 : ℝ) 1,
                (W' t * (connHiggsMatrix n A' Φ' c.γ c.γ' t -
                  connHiggsMatrix n A₂ Φ₂ c.γ c.γ' t) *
                  unipotentParallelTransport n A₂ Φ₂ c t) i j =
                connHiggsMatrix n A' Φ' c.γ c.γ' t i j -
                  connHiggsMatrix n A₂ Φ₂ c.γ c.γ' t i j := by
              intro t ht
              have hW'u : IsUnipotent (W' t) := unipotentInv_isUnipotent (hU'_u t ht)
              have hU₂u : IsUnipotent (unipotentParallelTransport n A₂ Φ₂ c t) := hU₂_u t ht
              have hMdiff0 : ∀ k l : Fin N, l.val < k.val + d1 →
                  (connHiggsMatrix n A' Φ' c.γ c.γ' t -
                    connHiggsMatrix n A₂ Φ₂ c.γ c.γ' t) k l = 0 := by
                intro k l hkl
                obtain ⟨hA_eq, hΦ_eq⟩ := hagree (c.γ t) (hγ_sh ht) k l hkl
                have hA' : A' k l (c.γ t) = A₂ k l (c.γ t) := hA_eq
                have hΦ' : Φ' k l (c.γ t) = Φ₂ k l (c.γ t) := hΦ_eq
                simp only [connHiggsMatrix, Matrix.sub_apply, Matrix.of_apply, hA', hΦ', sub_self]
              simp only [Matrix.mul_apply]
              rw [Finset.sum_eq_single j]
              · rw [hU₂u.1 j, mul_one, Finset.sum_eq_single i]
                · rw [hW'u.1 i, one_mul, Matrix.sub_apply]
                · intro k _ hki
                  by_cases hki_lt : k.val < i.val
                  · rw [hW'u.2 i k hki_lt, zero_mul]
                  · push Not at hki_lt
                    rw [hMdiff0 k j (by omega), mul_zero]
                · intro hi; exact (hi (Finset.mem_univ i)).elim
              · intro l _ hlj
                by_cases hlj_gt : j.val < l.val
                · rw [hU₂u.2 l j hlj_gt, mul_zero]
                · push Not at hlj_gt
                  have hlj_ne : l.val ≠ j.val := Fin.val_ne_of_ne hlj
                  have hs0 : ∑ k : Fin N, W' t i k *
                      (connHiggsMatrix n A' Φ' c.γ c.γ' t -
                        connHiggsMatrix n A₂ Φ₂ c.γ c.γ' t) k l = 0 := by
                    refine Finset.sum_eq_zero fun k _ => ?_
                    by_cases hki_lt : k.val < i.val
                    · rw [hW'u.2 i k hki_lt, zero_mul]
                    · push Not at hki_lt
                      rw [hMdiff0 k l (by omega), mul_zero]
                  rw [hs0, zero_mul]
              · intro hj; exact (hj (Finset.mem_univ j)).elim
            have hint_sub : ∫ t in (0 : ℝ)..1,
                (connHiggsMatrix n A' Φ' c.γ c.γ' t i j -
                  connHiggsMatrix n A₂ Φ₂ c.γ c.γ' t i j) = 0 := by
              have hceq : (∫ t in (0 : ℝ)..1, (W' t * (connHiggsMatrix n A' Φ' c.γ c.γ' t -
                  connHiggsMatrix n A₂ Φ₂ c.γ c.γ' t) *
                  unipotentParallelTransport n A₂ Φ₂ c t) i j) =
                  ∫ t in (0 : ℝ)..1, (connHiggsMatrix n A' Φ' c.γ c.γ' t i j -
                    connHiggsMatrix n A₂ Φ₂ c.γ c.γ' t i j) :=
                intervalIntegral.integral_congr fun t ht => by
                  rw [uIcc_of_le zero_le_one] at ht; exact hcoll t ht
              exact hceq.symm.trans hid.symm
            have hiΦd : IntervalIntegrable
                (fun t => (Φ' i j - Φ₂ i j) (c.γ t) * n ‖c.γ t‖ * ‖c.γ' t‖)
                volume 0 1 :=
              ((((hΦ'_c_rd i j).sub (hΦ₂_c_rd i j)).comp hγ_c hγ_sh).mul hnγ_c |>.mul
                c.cont_deriv.norm).intervalIntegrable_of_Icc (μ := volume) zero_le_one
            have hiAd : IntervalIntegrable
                (fun t => inner ℝ (A' i j (c.γ t) - A₂ i j (c.γ t)) (c.γ' t)) volume 0 1 :=
              (ContinuousOn.inner (𝕜 := ℝ)
                (((hDA' i j).cont_A.sub (hA₂ i j).cont_A).comp hγ_c hγ_ball)
                c.cont_deriv).intervalIntegrable_of_Icc (μ := volume) zero_le_one
            have hIeq : dopplerXRay n (Φ' i j - Φ₂ i j)
                (fun z => A' i j z - A₂ i j z) c.γ c.γ' =
                ∫ t in (0 : ℝ)..1,
                  (connHiggsMatrix n A' Φ' c.γ c.γ' t i j -
                    connHiggsMatrix n A₂ Φ₂ c.γ c.γ' t i j) := by
              simp only [dopplerXRay, geodesicXRayIntegral, oneFormXRayIntegral]
              rw [← intervalIntegral.integral_add hiΦd hiAd]
              refine intervalIntegral.integral_congr fun t _ => ?_
              simp only [connHiggsMatrix, Matrix.of_apply, Pi.sub_apply, inner_sub_left]; ring
            rw [hIeq, hint_sub]
        -- Smoothly extend each outer-shell potential `u` from `r_step d1` to `closedBall 0 R`,
        -- agreeing identically with `u` and `A' - A₂` outside `ball 0 (r_step (d1 + 1))`!
        have hext_d1 : ∀ i j : Fin N, j.val = i.val + d1 →
            ∃ (u_ext : E3 → ℝ) (grad_u : E3 → E3) (Dgrad_u : E3 → E3 →L[ℝ] E3),
              ContinuousOn u_ext (Metric.closedBall 0 R) ∧
              (∀ x ∈ Metric.sphere (0 : E3) R, u_ext x = 0) ∧
              (∀ x ∈ Metric.closedBall (0 : E3) R,
                HasFDerivWithinAt u_ext (innerSL ℝ (grad_u x)) (Metric.closedBall 0 R) x) ∧
              IsC1VectorFieldOnBall grad_u Dgrad_u R ∧
              (∀ x ∈ Metric.closedBall (0 : E3) R \ Metric.ball 0 (r_step (d1 + 1)),
                grad_u x = A' i j x - A₂ i j x) := by
          intro i j hij
          obtain ⟨u, hu_c, hu_bdry, hu_d⟩ := (hdop_d1 i j hij).2
          have hAdiff : IsC1VectorFieldOnBall (fun z => A' i j z - A₂ i j z)
              (fun z => DA' i j z - DA₂ i j z) R :=
            ⟨fun z hz => ((hDA' i j).hasFDeriv z hz).fun_sub ((hA₂ i j).hasFDeriv z hz),
              (hDA' i j).cont_A.sub (hA₂ i j).cont_A, (hDA' i j).cont_DA.sub (hA₂ i j).cont_DA⟩
          obtain ⟨u_ext, grad_u, Dgrad_u, h1, h2, h3, h4, h5⟩ :=
            outerShell_cutoff_potential_ext (hr_step_pos d1) (hr_step_lt d1) hrd2_R hAdiff
              hu_c hu_bdry hu_d
          exact ⟨u_ext, grad_u, Dgrad_u, h1, h2, h3, h4, fun x hx => (h5 x hx).2⟩
        let u_ex : Fin N → Fin N → E3 → ℝ := fun i j =>
          if h : j.val = i.val + d1 then Classical.choose (hext_d1 i j h) else 0
        let grad_ex : Fin N → Fin N → E3 → E3 := fun i j =>
          if h : j.val = i.val + d1 then
            Classical.choose (Classical.choose_spec (hext_d1 i j h))
          else 0
        let Dgrad_ex : Fin N → Fin N → E3 → E3 →L[ℝ] E3 := fun i j =>
          if h : j.val = i.val + d1 then
            Classical.choose (Classical.choose_spec (Classical.choose_spec (hext_d1 i j h)))
          else 0
        have hu_ex_spec : ∀ i j : Fin N, ∀ h : j.val = i.val + d1,
            ContinuousOn (u_ex i j) (Metric.closedBall 0 R) ∧
            (∀ x ∈ Metric.sphere (0 : E3) R, u_ex i j x = 0) ∧
            (∀ x ∈ Metric.closedBall (0 : E3) R,
              HasFDerivWithinAt (u_ex i j) (innerSL ℝ (grad_ex i j x))
                (Metric.closedBall 0 R) x) ∧
            IsC1VectorFieldOnBall (grad_ex i j) (Dgrad_ex i j) R ∧
            (∀ x ∈ Metric.closedBall (0 : E3) R \ Metric.ball 0 (r_step (d1 + 1)),
              grad_ex i j x = A' i j x - A₂ i j x) := by
          intro i j hij
          dsimp only [u_ex, grad_ex, Dgrad_ex]
          rw [dite_eq_left hij, dite_eq_left hij, dite_eq_left hij]
          exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
            (hext_d1 i j hij)))
        let H := elemUnipotentGauge d1 u_ex
        let gradH : Fin N → Fin N → E3 → E3 :=
          fun i j x => if j.val = i.val + d1 then -grad_ex i j x else 0
        let DgradH : Fin N → Fin N → E3 → E3 →L[ℝ] E3 :=
          fun i j x => if j.val = i.val + d1 then -Dgrad_ex i j x else 0
        have hH_gauge : IsC1UnipotentGaugeOnBall H gradH DgradH R := by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro x hx
            exact (elemUnipotentGauge_action hd1 (u := u_ex) (gradu := grad_ex)
              (hsu'_ext x hx)).1
          · intro x hx
            ext i j
            simp only [H, elemUnipotentGauge, Matrix.of_apply]
            split_ifs with hij
            · rw [(hu_ex_spec i j hij).2.1 x hx, sub_zero]
            · rw [sub_zero]
          · intro i j
            by_cases hij : j.val = i.val + d1
            · exact ((continuousOn_const (c := (1 : Matrix (Fin N) (Fin N) ℝ) i j)).sub
                (hu_ex_spec i j hij).1).congr fun x _ => by simp [H, elemUnipotentGauge, hij]
            · exact (continuousOn_const (c := (1 : Matrix (Fin N) (Fin N) ℝ) i j)).congr
                fun x _ => by simp [H, elemUnipotentGauge, hij]
          · intro i j x hx
            by_cases hij : j.val = i.val + d1
            · have h1 := (hasFDerivWithinAt_const (𝕜 := ℝ) ((1 : Matrix (Fin N) (Fin N) ℝ) i j) x
                (Metric.closedBall 0 R)).fun_sub ((hu_ex_spec i j hij).2.2.1 x hx)
              have hfun : (fun z => H z i j) =
                  fun z => (1 : Matrix (Fin N) (Fin N) ℝ) i j - u_ex i j z := by
                funext z; simp [H, elemUnipotentGauge, hij]
              rw [hfun]
              convert h1 using 1
              ext w; simp [gradH, hij, innerSL_apply_apply]
            · have hfun : (fun z => H z i j) = fun _ => (1 : Matrix (Fin N) (Fin N) ℝ) i j := by
                funext z; simp [H, elemUnipotentGauge, hij]
              rw [hfun]
              have h1 := hasFDerivWithinAt_const (𝕜 := ℝ) ((1 : Matrix (Fin N) (Fin N) ℝ) i j) x
                (Metric.closedBall 0 R)
              simpa [gradH, hij] using h1
          · intro i j
            by_cases hij : j.val = i.val + d1
            · have hc1 := (hu_ex_spec i j hij).2.2.2.1
              refine ⟨fun x hx => ?_, ?_, ?_⟩
              · have hfeq : gradH i j = fun z => -grad_ex i j z := by
                  funext z; simp [gradH, hij]
                rw [hfeq]; simpa [DgradH, hij] using (hc1.hasFDeriv x hx).fun_neg
              · have hfeq : gradH i j = fun z => -grad_ex i j z := by
                  funext z; simp [gradH, hij]
                rw [hfeq]; exact hc1.cont_A.neg
              · have hfeq : DgradH i j = fun z => -Dgrad_ex i j z := by
                  funext z; simp [DgradH, hij]
                rw [hfeq]; exact hc1.cont_DA.neg
            · refine ⟨fun x _ => ?_, ?_, ?_⟩
              · simpa [gradH, DgradH, hij] using
                  hasFDerivWithinAt_const (𝕜 := ℝ) (0 : E3) x (Metric.closedBall 0 R)
              · simpa [gradH, hij] using
                  (continuousOn_const : ContinuousOn (fun _ : E3 => (0 : E3)) _)
              · simpa [DgradH, hij] using
                  (continuousOn_const : ContinuousOn (fun _ : E3 => (0 : E3 →L[ℝ] E3)) _)
          · intro x _ i j hij
            simp [gradH, show ¬(j.val = i.val + d1) by omega]
        obtain ⟨DgradGH, hGH_gauge⟩ := isC1UnipotentGauge_mul hG hH_gauge
        refine ⟨fun x => G x * H x,
          fun i j x => ∑ k : Fin N, (G x i k • gradH k j x + H x k j • gradG i k x),
          DgradGH, hGH_gauge, fun x hx i j hij => ?_⟩
        have hx_rd1 : x ∈ Metric.closedBall (0 : E3) R \ Metric.ball 0 (r_step d1) :=
          ⟨hx.1, fun hb => hx.2 (Metric.ball_subset_ball (hr_step_lt d1).le hb)⟩
        obtain ⟨hmulA, hmulΦ⟩ := gaugeTransform_mul (A := A₁) (Φ := Φ₁)
          (gradG := gradG) (gradH := gradH) (hG.unipotent x hx.1) (hH_gauge.unipotent x hx.1)
        rw [hmulA i j, hmulΦ i j]
        obtain ⟨_, hlt_act, heq_act⟩ := elemUnipotentGauge_action hd1 (u := u_ex) (gradu := grad_ex)
          (hsu'_rd x hx_rd1)
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hij) with hlt | heq
        · rw [(hlt_act i j hlt).1, (hlt_act i j hlt).2]
          exact hagree x hx_rd1 i j hlt
        · rw [(heq_act i j heq).1, (heq_act i j heq).2, (hu_ex_spec i j heq).2.2.2.2 x hx]
          exact ⟨by abel, (hdop_d1 i j heq).1 x hx_rd1⟩
  obtain ⟨G, gradG, DgradG, hG, hagree⟩ := hind N le_rfl
  refine ⟨G, gradG, DgradG, hG, ?_, ?_⟩
  · intro i j x hx
    have hxN : x ∈ Metric.closedBall (0 : E3) R \ Metric.ball 0 (r_step N) :=
      ⟨hx.1, fun hb => hx.2 (Metric.ball_subset_ball (hr_step_lt_r1 N le_rfl).le hb)⟩
    exact (hagree x hxN i j (by omega)).1
  · intro i j x hx
    have hxN : x ∈ Metric.closedBall (0 : E3) R \ Metric.ball 0 (r_step N) :=
      ⟨hx.1, fun hb => hx.2 (Metric.ball_subset_ball (hr_step_lt_r1 N le_rfl).le hb)⟩
    exact (hagree x hxN i j (by omega)).2

/-- Concrete strongly curved 3D finite-amplitude nonlinear unipotent `U_N(ℝ)` non-abelian
connection & Higgs rigidity witness on `B_R ⊂ ℝ³` for `n(r) = 1 + 10 r²` (`quadIndex 1 10`,
arbitrary amplitude, arbitrary matrix dimension `N : ℕ`). -/
theorem quadIndex_nonlinear_unipotent_nonAbelian_rigidity_3D_example {N : ℕ} {R : ℝ} (hR : 0 < R)
    {A₁ A₂ : Fin N → Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {DA₁ DA₂ : Fin N → Fin N → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    {Φ₁ Φ₂ : Fin N → Fin N → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hA₁ : ∀ i j : Fin N, IsC1VectorFieldOnBall (A₁ i j) (DA₁ i j) R)
    (hA₂ : ∀ i j : Fin N, IsC1VectorFieldOnBall (A₂ i j) (DA₂ i j) R)
    (hΦ₁ : ∀ i j : Fin N, ContinuousOn (Φ₁ i j) (Metric.closedBall 0 R))
    (hΦ₂ : ∀ i j : Fin N, ContinuousOn (Φ₂ i j) (Metric.closedBall 0 R))
    (hsu₁ : IsStrictlyUpperTriangularField A₁ Φ₁ (Metric.closedBall 0 R))
    (hsu₂ : IsStrictlyUpperTriangularField A₂ Φ₂ (Metric.closedBall 0 R))
    (hscat : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ c : AdmissibleRadialCurve R x y,
        radialLen (quadIndex 1 10) c.γ c.γ' = radialBdryDist (quadIndex 1 10) R x y →
        unipotentParallelTransport (quadIndex 1 10) A₁ Φ₁ c 1 =
          unipotentParallelTransport (quadIndex 1 10) A₂ Φ₂ c 1) :
    ∃ (G : EuclideanSpace ℝ (Fin 3) → Matrix (Fin N) (Fin N) ℝ)
      (gradG : Fin N → Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (DgradG : Fin N → Fin N → EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)),
      IsC1UnipotentGaugeOnBall G gradG DgradG R ∧
      (∀ i j : Fin N, ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
        gaugeTransformConn G (fun z => unipotentInv (G z)) gradG A₁ i j x = A₂ i j x) ∧
      (∀ i j : Fin N, ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
        gaugeTransformHiggs G (fun z => unipotentInv (G z)) Φ₁ i j x = Φ₂ i j x) :=
  curved_herglotz_nonlinear_unipotent_nonAbelian_rigidity_3D hR
    (quadIndex_isC2SimpleHerglotzRadial hR one_pos (by norm_num)) hA₁ hA₂ hΦ₁ hΦ₂ hsu₁ hsu₂ hscat

end MathlibExt.Analysis.Scattering.CurvedHerglotzNonAbelianConnectionRigidity3D
