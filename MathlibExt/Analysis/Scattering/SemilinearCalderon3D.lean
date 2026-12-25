/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D
public import Mathlib.Analysis.PSeries
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Realizable Weak `H¹ ∩ C` Semilinear 3D Elliptic Calderón Problem (Higher-Order Linearization)

Formalizes **Track E Rung 1**: higher-order linearization uniqueness and explicit logarithmic
stability for the 3D semilinear elliptic Calderón problem
$$-\Delta u + q(x)\, u^m = 0 \quad \text{in } Q_L = (-L/2, L/2]^3 \qquad (m \ge 2)$$
directly in the realizable weak Sobolev-continuous energy space `H¹(Q_L) ∩ C(closedBox3 L)` (zero
global-`C²` corner vacuity; works for all `C²` traces including `cornerSqTrace`, all continuous
signed potentials `q ∈ C(closedBox3 L)`, and all integer powers `m ≥ 2` with ZERO smallness or
positivity assumptions on `q`):

1. **Section 1 (`DirichletGreen3D`):**
   - Exact 3D Dirichlet sine eigenbasis `dirSine3D L n` on `Q_L`, eigenvalues
     `dirEig3D L n = (π / L)² ((n₀ + 1)² + (n₁ + 1)² + (n₂ + 1)²)`, AM-GM 3D summability
     `∑_n (dirEig3D L n)⁻² < ∞`, and exact Parseval completeness via triply-odd extension to
     `UnitAddTorus (Fin 3)`.
   - Bounded Dirichlet Green's operator `dirichletGreenC : L²(Q_L) → C(closedBox3 L, ℝ)` and
     `dirichletGreenH10 : L²(Q_L) → H10Box3 L hL` satisfying `‖G₀ f‖_∞ ≤ C_G(L) ‖f‖_{L²}` and the
     exact weak Poisson identity `∫_{Q_L} ∇(G₀ f) · ∇φ = ∫_{Q_L} f φ` for all `φ ∈ H10Box3 L hL`.
2. **Section 2 (`WeakSemilinearSolver3D`):**
   - Realizable weak harmonic lift `weakHarmLiftC L hL g = g + G₀ (Δ g)` in
     `C(closedBox3 L, ℝ) ∩ H1Box3 L` for every `C²` trace `g` (including `cornerSqTrace`).
   - Strict Banach fixed-point solver (`ContractingWith.fixedPoint`) on small `C²` traces yielding
     the unique weak `H¹(Q_L) ∩ C(closedBox3 L)` solution `u_g` to `-Δ u + q u^m = 0` with exact
     boundary trace `u_g - g ∈ H10Box3 L hL`, plus the realizable weak `H¹` nonlinear DtN pairing
     `weakSemilinearDtN`.
3. **Section 3 (`HigherOrderLinearization3D`):**
   - Exact combinatorial inclusion-exclusion polarization identity
     `∑_{S ⊆ Fin m} (-1)^{m - |S|} (∑_{j ∈ S} a_j)^m = m! ∏_j a_j`.
   - Exact `m`-th mixed-difference linearization limit recovering
     `m! ∫_{Q_L} q(x) f₀(x) f₁(x) ⋯ f_m(x) dx` for arbitrary harmonic `f₀, ..., f_m`, plus an
     explicit quantitative noise bound for noisy DtN data.
4. **Section 4 (`SemilinearUniquenessAndLogStability3D`):**
   - Exact harmonic-exponential Fourier recovery (zero CGO remainders!) for every `m ≥ 2`.
   - Global uniqueness `semilinear_calderon_uniqueness_3D`, explicit logarithmic `H⁻¹(Q_L)`
     stability `semilinear_calderon_log_stability_3D`, and non-vacuous witness
     `concrete_semilinear_calderon_witness_3D`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Real
open scoped BigOperators RealInnerProductSpace _root_.InnerProductSpace
open scoped ENNReal NNReal ComplexConjugate
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT
open MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D (b3)
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D (VanishesBoxBdryR)
open MathlibExt.Analysis.Scattering.WeakH1CalderonStability3D
open MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D

namespace MathlibExt.Analysis.Scattering.SemilinearCalderon3D

lemma sl_cont_finset_sum {ι α β : Type*} [TopologicalSpace α]
    [AddCommMonoid β] [TopologicalSpace β] [ContinuousAdd β]
    (s : Finset ι) {f : ι → α → β} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma sl_cont_finset_prod {ι α β : Type*} [TopologicalSpace α]
    [CommMonoid β] [TopologicalSpace β] [ContinuousMul β]
    (s : Finset ι) {f : ι → α → β} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have hfun : (fun x => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x :=
      funext fun x => Finset.prod_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma sl_integrable_finset_sum {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a => ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma sl_integral_finset_sum {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha, integral_add (hf a (Finset.mem_insert_self a s))
      (sl_integrable_finset_sum s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- Real 3D Laplacian `Δ f(x) = ∑_{j : Fin 3} ∂_j² f(x)` along the standard orthonormal basis `b3`.
-/
def laplacianR (f : R3 → ℝ) (x : R3) : ℝ :=
  ∑ j : Fin 3, dirDerivR b3 j (dirDerivR b3 j f) x

lemma sl_inner_b3 (j : Fin 3) (x : R3) : ⟪b3 j, x⟫ = x j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  match j with
  | 0 => simp [b3, EuclideanSpace.basisFun_apply]
  | 1 => simp [b3, EuclideanSpace.basisFun_apply]
  | 2 => simp [b3, EuclideanSpace.basisFun_apply]

private lemma sl_mem_closedBox3_of_coord {L : ℝ} {x : R3}
    (hx : ∀ j : Fin 3, -L / 2 ≤ x j ∧ x j ≤ L / 2) : x ∈ closedBox3 L := by
  refine ⟨fun j => x j, fun j _ => hx j, ?_⟩
  ext j; rw [← sl_inner_b3 j, boxCoordEquiv_inner]

private lemma sl_mem_closedBox3_coord {L : ℝ} {x : R3} (hx : x ∈ closedBox3 L) (j : Fin 3) :
    -L / 2 ≤ x j ∧ x j ≤ L / 2 := by
  rcases hx with ⟨t, ht, rfl⟩
  have heq : (boxCoordEquiv b3 t) j = t j := by
    rw [← sl_inner_b3 j, boxCoordEquiv_inner]
  rw [heq]; exact ht j (Set.mem_univ j)

lemma integrableOn_boxSetND_of_continuousR (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ)
    {f : R3 → ℝ} (hf : Continuous f) :
    IntegrableOn f (boxSetND b L) volume := by
  have hcont_b : Continuous (boxCoordEquiv b) :=
    b.repr.symm.continuous.comp (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ))
  have hcomp : IsCompact
      (boxCoordEquiv b '' (Set.univ.pi fun _ : Fin 3 => Set.Icc (-L / 2) (L / 2))) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).image hcont_b
  refine (hf.continuousOn.integrableOn_compact hcomp).mono_set fun x hx =>
    ⟨fun j => ⟪b j, x⟫, fun j _ => ⟨(hx j).1.le, (hx j).2⟩, ?_⟩
  change b.repr.symm (WithLp.toLp 2 (fun j => ⟪b j, x⟫)) = x
  have heq : WithLp.toLp 2 (fun j : Fin 3 => ⟪b j, x⟫) = b.repr x := by
    ext j; simp [b.repr_apply_apply]
  rw [heq, LinearIsometryEquiv.symm_apply_apply]

lemma integrableOn_boxSetND_of_continuousC (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ)
    {f : R3 → ℂ} (hf : Continuous f) :
    IntegrableOn f (boxSetND b L) volume := by
  have hcont_b : Continuous (boxCoordEquiv b) :=
    b.repr.symm.continuous.comp (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ))
  have hcomp : IsCompact
      (boxCoordEquiv b '' (Set.univ.pi fun _ : Fin 3 => Set.Icc (-L / 2) (L / 2))) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).image hcont_b
  refine (hf.continuousOn.integrableOn_compact hcomp).mono_set fun x hx =>
    ⟨fun j => ⟪b j, x⟫, fun j _ => ⟨(hx j).1.le, (hx j).2⟩, ?_⟩
  change b.repr.symm (WithLp.toLp 2 (fun j => ⟪b j, x⟫)) = x
  have heq : WithLp.toLp 2 (fun j : Fin 3 => ⟪b j, x⟫) = b.repr x := by
    ext j; simp [b.repr_apply_apply]
  rw [heq, LinearIsometryEquiv.symm_apply_apply]

private lemma setIntegral_iUnion_fintype_aux {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : ι → Set R3} {f : R3 → E}
    (hs : ∀ i, MeasurableSet (s i)) (hdisj : Pairwise (Function.onFun Disjoint s))
    (hf : ∀ i, IntegrableOn f (s i) volume) :
    ∫ x in ⋃ i, s i, f x = ∑ i, ∫ x in s i, f x := by
  have hu : (⋃ i, s i) = ⋃ i ∈ (Finset.univ : Finset ι), s i := by simp
  rw [hu]
  exact integral_biUnion_finset Finset.univ (fun i _ => hs i)
    (fun i _ j _ hij => hdisj hij) (fun i _ => hf i)

private lemma h1ValLp_embH1_ae {L : ℝ} (hL : 0 < L) {u : R3 → ℝ} (hu : ContDiff ℝ 1 u) :
    (h1ValLp L (embH1 L hL u hu) : R3 → ℝ) =ᵐ[μBox3 L] u :=
  h1ValLp_embH1_coeFn L hL u hu

/-! ## Section 1: Exact 3D Dirichlet Sine-Series Green's Operator `G₀ : L²(Q_L) → H¹₀ ∩ C₀` -/

section DirichletGreen3D

/-- 1D `L²`-normalized Dirichlet sine mode on `(-L/2, L/2]`:
`s_k(t) = √(2/L) · sin(π (k + 1) (t + L/2) / L)`. -/
def dirSine1D (L : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt (2 / L) * Real.sin (Real.pi * ((k : ℝ) + 1) * (t + L / 2) / L)

/-- 3D `L²`-normalized Dirichlet sine eigenfunction `φ_n(x) = ∏_{j : Fin 3} dirSine1D L (n j) (x j)`
on the cube `Q_L = (-L/2, L/2]³`. -/
def dirSine3D (L : ℝ) (n : Fin 3 → ℕ) (x : R3) : ℝ :=
  dirSine1D L (n 0) (x 0) * dirSine1D L (n 1) (x 1) * dirSine1D L (n 2) (x 2)

/-- Exact 3D Dirichlet Laplacian eigenvalue `λ_n = (π/L)² ((n₀ + 1)² + (n₁ + 1)² + (n₂ + 1)²)`
for `dirSine3D L n`. -/
def dirEig3D (L : ℝ) (n : Fin 3 → ℕ) : ℝ :=
  (Real.pi / L) ^ 2 *
    (((n 0 : ℝ) + 1) ^ 2 + ((n 1 : ℝ) + 1) ^ 2 + ((n 2 : ℝ) + 1) ^ 2)

lemma dirEig3D_pos {L : ℝ} (hL : 0 < L) (n : Fin 3 → ℕ) : 0 < dirEig3D L n := by
  unfold dirEig3D
  have h0 : (0 : ℝ) < (n 0 : ℝ) + 1 := by positivity
  have h1 : (0 : ℝ) < (n 1 : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < (n 2 : ℝ) + 1 := by positivity
  have hpi : 0 < Real.pi / L := div_pos Real.pi_pos hL
  positivity

lemma abs_dirSine1D_le {L : ℝ} (_hL : 0 < L) (k : ℕ) (t : ℝ) :
    |dirSine1D L k t| ≤ Real.sqrt (2 / L) := by
  unfold dirSine1D
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (Real.sqrt_nonneg _)).trans_eq
    (mul_one _)

lemma abs_dirSine3D_le {L : ℝ} (hL : 0 < L) (n : Fin 3 → ℕ) (x : R3) :
    |dirSine3D L n x| ≤ Real.sqrt (2 / L) ^ 3 := by
  unfold dirSine3D
  rw [abs_mul, abs_mul, pow_succ, pow_two]
  have h0 := abs_dirSine1D_le hL (n 0) (x 0)
  have h1 := abs_dirSine1D_le hL (n 1) (x 1)
  have h2 := abs_dirSine1D_le hL (n 2) (x 2)
  exact mul_le_mul (mul_le_mul h0 h1 (abs_nonneg _) (Real.sqrt_nonneg _)) h2
    (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

lemma dirSine1D_neg_half {L : ℝ} (_hL : 0 < L) (k : ℕ) :
    dirSine1D L k (-L / 2) = 0 := by
  unfold dirSine1D
  have h0 : -L / 2 + L / 2 = 0 := by ring
  rw [h0, mul_zero, zero_div, Real.sin_zero, mul_zero]

lemma dirSine1D_pos_half {L : ℝ} (hL : 0 < L) (k : ℕ) :
    dirSine1D L k (L / 2) = 0 := by
  unfold dirSine1D
  have harg : Real.pi * ((k : ℝ) + 1) * (L / 2 + L / 2) / L = ((k + 1 : ℕ) : ℝ) * Real.pi := by
    push_cast; field_simp [hL.ne']; ring
  rw [harg, Real.sin_nat_mul_pi, mul_zero]

lemma dirSine1D_contDiff (L : ℝ) (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (dirSine1D L k) := by
  unfold dirSine1D
  have harg : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => Real.pi * ((k : ℝ) + 1) * (t + L / 2) / L) :=
    ((contDiff_const.mul (contDiff_id.add contDiff_const)).div_const L)
  exact contDiff_const.mul (Real.contDiff_sin.comp harg)

lemma dirSine3D_contDiff (L : ℝ) (n : Fin 3 → ℕ) : ContDiff ℝ (⊤ : ℕ∞) (dirSine3D L n) := by
  unfold dirSine3D
  have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : R3 => dirSine1D L (n 0) (x 0)) :=
    (dirSine1D_contDiff L (n 0)).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : R3 => dirSine1D L (n 1) (x 1)) :=
    (dirSine1D_contDiff L (n 1)).comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun x : R3 => dirSine1D L (n 2) (x 2)) :=
    (dirSine1D_contDiff L (n 2)).comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  exact (h0.mul h1).mul h2

lemma dirSine3D_vanishesBoxBdry {L : ℝ} (hL : 0 < L) (n : Fin 3 → ℕ) :
    VanishesBoxBdryR L (dirSine3D L n) := by
  intro j y _
  have hcoord : ∀ t : ℝ, (boxPoint b3 j t y) j = t := fun t => by
    have hi := boxPoint_inner_same b3 j t y
    have hinner : ⟪b3 j, boxPoint b3 j t y⟫ = (boxPoint b3 j t y) j := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      fin_cases j <;> simp [b3, EuclideanSpace.basisFun_apply]
    linarith
  constructor <;>
    · unfold dirSine3D
      match j with
      | 0 => simp only [hcoord, dirSine1D_pos_half hL, dirSine1D_neg_half hL, zero_mul]
      | 1 => simp only [hcoord, dirSine1D_pos_half hL, dirSine1D_neg_half hL, mul_zero, zero_mul]
      | 2 => simp only [hcoord, dirSine1D_pos_half hL, dirSine1D_neg_half hL, mul_zero]

/-- Elementary 3-variable AM-GM inequality in `ℝ`:
`27 * (a * b * c) ≤ (a + b + c) ^ 3` for `a, b, c ≥ 0`. -/
private lemma am_gm_three_cube {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    27 * (a * b * c) ≤ (a + b + c) ^ 3 := by
  have h3 : (a * b * c) ^ ((1 : ℝ) / 3) ≤ (a + b + c) / 3 := by
    have hw := Real.geom_mean_le_arith_mean3_weighted
      (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (0 : ℝ) ≤ 1 / 3)
      (by norm_num : (0 : ℝ) ≤ 1 / 3) ha hb hc (by norm_num)
    rw [← Real.mul_rpow ha hb, ← Real.mul_rpow (mul_nonneg ha hb) hc] at hw
    linarith
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (mul_nonneg (mul_nonneg ha hb) hc) _) h3 3
  have hlhs : ((a * b * c) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = a * b * c := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg (mul_nonneg ha hb) hc)]
    norm_num
  rw [hlhs] at hpow
  linarith

/-- **3D Inverse-Square Eigenvalue Summability (`∑_{n ∈ ℕ³} λ_n⁻² < ∞`):**
Key 3D Sobolev regularity (`H² ↪ C⁰` in `d = 3`) proved purely via 3-variable AM-GM and `p = 4/3 >
1`
p-series summability! -/
theorem summable_inv_dirEig3D_sq {L : ℝ} (hL : 0 < L) :
    Summable (fun n : Fin 3 → ℕ => (dirEig3D L n)⁻¹ ^ 2) := by
  have hp1 : Summable (fun k : ℕ => (((k : ℝ) + 1) ^ ((4 : ℝ) / 3))⁻¹) := by
    have h := (Real.summable_nat_rpow_inv (p := (4 : ℝ) / 3)).mpr (by norm_num)
    simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h
  have hprod : Summable (fun n : Fin 3 → ℕ =>
      (((n 0 : ℝ) + 1) ^ ((4 : ℝ) / 3))⁻¹ *
      (((n 1 : ℝ) + 1) ^ ((4 : ℝ) / 3))⁻¹ *
      (((n 2 : ℝ) + 1) ^ ((4 : ℝ) / 3))⁻¹) := by
    have h2 : Summable (fun p : ℕ × ℕ =>
        (((p.1 : ℝ) + 1) ^ ((4 : ℝ) / 3))⁻¹ * (((p.2 : ℝ) + 1) ^ ((4 : ℝ) / 3))⁻¹) :=
      hp1.mul_of_nonneg hp1 (fun _ => by positivity) (fun _ => by positivity)
    have h3 : Summable (fun p : (ℕ × ℕ) × ℕ =>
        ((((p.1.1 : ℝ) + 1) ^ ((4 : ℝ) / 3))⁻¹ * (((p.1.2 : ℝ) + 1) ^ ((4 : ℝ) / 3))⁻¹) *
        (((p.2 : ℝ) + 1) ^ ((4 : ℝ) / 3))⁻¹) :=
      h2.mul_of_nonneg hp1 (fun _ => by positivity) (fun _ => by positivity)
    refine h3.comp_injective (i := fun n : Fin 3 → ℕ => ((n 0, n 1), n 2)) fun a b h => ?_
    ext i
    match i with
    | 0 => exact congrArg (fun p => p.1.1) h
    | 1 => exact congrArg (fun p => p.1.2) h
    | 2 => exact congrArg Prod.snd h
  set C : ℝ := (L / Real.pi) ^ 4 / 9
  refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_) (hprod.mul_left C)
  have ha : (0 : ℝ) < (n 0 : ℝ) + 1 := by positivity
  have hb : (0 : ℝ) < (n 1 : ℝ) + 1 := by positivity
  have hc : (0 : ℝ) < (n 2 : ℝ) + 1 := by positivity
  set S : ℝ := ((n 0 : ℝ) + 1) ^ 2 + ((n 1 : ℝ) + 1) ^ 2 + ((n 2 : ℝ) + 1) ^ 2
  have hS_pos : 0 < S := by dsimp only [S]; positivity
  have ham : 27 * (((n 0 : ℝ) + 1) ^ 2 * ((n 1 : ℝ) + 1) ^ 2 * ((n 2 : ℝ) + 1) ^ 2) ≤ S ^ 3 :=
    am_gm_three_cube (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)
  have hS2 : 9 * ((((n 0 : ℝ) + 1) ^ ((4 : ℝ) / 3)) * (((n 1 : ℝ) + 1) ^ ((4 : ℝ) / 3)) *
      (((n 2 : ℝ) + 1) ^ ((4 : ℝ) / 3))) ≤ S ^ 2 := by
    have hpow := Real.rpow_le_rpow (by positivity) ham (by norm_num : (0 : ℝ) ≤ 2 / 3)
    have hrhs : (S ^ (3 : ℕ)) ^ ((2 : ℝ) / 3) = S ^ 2 := by
      rw [← Real.rpow_natCast S 3, ← Real.rpow_mul hS_pos.le]; norm_num
    have h27 : (27 : ℝ) ^ ((2 : ℝ) / 3) = 9 := by
      rw [show (27 : ℝ) = (3 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast (3 : ℝ) 3,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
    have hprod_r : (((n 0 : ℝ) + 1) ^ 2 * ((n 1 : ℝ) + 1) ^ 2 * ((n 2 : ℝ) + 1) ^ 2) ^
        ((2 : ℝ) / 3) =
        (((n 0 : ℝ) + 1) ^ ((4 : ℝ) / 3)) * (((n 1 : ℝ) + 1) ^ ((4 : ℝ) / 3)) *
          (((n 2 : ℝ) + 1) ^ ((4 : ℝ) / 3)) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity)]
      have hf : ∀ t : ℝ, 0 ≤ t → (t ^ (2 : ℕ)) ^ ((2 : ℝ) / 3) = t ^ ((4 : ℝ) / 3) := fun t ht => by
        rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht]; norm_num
      rw [hf _ ha.le, hf _ hb.le, hf _ hc.le]
    rw [Real.mul_rpow (by norm_num) (by positivity), h27, hprod_r, hrhs] at hpow
    exact hpow
  have hinv_S : (S ^ 2)⁻¹ ≤ (1 / 9 : ℝ) * ((((n 0 : ℝ) + 1) ^ ((4 : ℝ) / 3))⁻¹ *
      (((n 1 : ℝ) + 1) ^ ((4 : ℝ) / 3))⁻¹ * (((n 2 : ℝ) + 1) ^ ((4 : ℝ) / 3))⁻¹) := by
    have hinv := inv_anti₀ (by positivity) hS2
    refine hinv.trans_eq ?_
    simp only [mul_inv_rev, one_div]; ring
  have heig_eq : (dirEig3D L n)⁻¹ ^ 2 = (L / Real.pi) ^ 4 * (S ^ 2)⁻¹ := by
    unfold dirEig3D; dsimp only [S]
    field_simp [hL.ne', Real.pi_pos.ne', hS_pos.ne']
  rw [heig_eq]
  calc (L / Real.pi) ^ 4 * (S ^ 2)⁻¹
      ≤ (L / Real.pi) ^ 4 * ((1 / 9 : ℝ) * ((((n 0 : ℝ) + 1) ^ ((4 : ℝ) / 3))⁻¹ *
          (((n 1 : ℝ) + 1) ^ ((4 : ℝ) / 3))⁻¹ * (((n 2 : ℝ) + 1) ^ ((4 : ℝ) / 3))⁻¹)) :=
        mul_le_mul_of_nonneg_left hinv_S (by positivity)
    _ = C * _ := by dsimp only [C]; ring

/-- 1D sine integral orthogonality on `(-L/2, L/2]`:
`∫_{-L/2}^{L/2} dirSine1D L a t * dirSine1D L b t dt = if a = b then 1 else 0`. -/
lemma integral_dirSine1D_mul {L : ℝ} (hL : 0 < L) (a b : ℕ) :
    ∫ t in (-L / 2)..(L / 2), dirSine1D L a t * dirSine1D L b t = if a = b then 1 else 0 := by
  have hsub : ∀ t : ℝ, dirSine1D L a t * dirSine1D L b t =
      (1 / L) * (Real.cos (Real.pi * ((a : ℝ) - (b : ℝ)) * (t + L / 2) / L) -
        Real.cos (Real.pi * ((a : ℝ) + (b : ℝ) + 2) * (t + L / 2) / L)) := fun t => by
    unfold dirSine1D
    have hsq : Real.sqrt (2 / L) * Real.sqrt (2 / L) = 2 / L :=
      Real.mul_self_sqrt (by positivity)
    have hprod : ∀ x y : ℝ, Real.sin x * Real.sin y = (Real.cos (x - y) - Real.cos (x + y)) / 2 :=
      fun x y => by rw [Real.cos_sub, Real.cos_add]; ring
    have harg1 : Real.pi * ((a : ℝ) + 1) * (t + L / 2) / L -
        Real.pi * ((b : ℝ) + 1) * (t + L / 2) / L =
        Real.pi * ((a : ℝ) - (b : ℝ)) * (t + L / 2) / L := by ring
    have harg2 : Real.pi * ((a : ℝ) + 1) * (t + L / 2) / L +
        Real.pi * ((b : ℝ) + 1) * (t + L / 2) / L =
        Real.pi * ((a : ℝ) + (b : ℝ) + 2) * (t + L / 2) / L := by ring
    calc Real.sqrt (2 / L) * Real.sin (Real.pi * ((a : ℝ) + 1) * (t + L / 2) / L) *
          (Real.sqrt (2 / L) * Real.sin (Real.pi * ((b : ℝ) + 1) * (t + L / 2) / L))
        = (Real.sqrt (2 / L) * Real.sqrt (2 / L)) *
          (Real.sin (Real.pi * ((a : ℝ) + 1) * (t + L / 2) / L) *
            Real.sin (Real.pi * ((b : ℝ) + 1) * (t + L / 2) / L)) := by ring
      _ = (2 / L) * ((Real.cos (Real.pi * ((a : ℝ) - (b : ℝ)) * (t + L / 2) / L) -
            Real.cos (Real.pi * ((a : ℝ) + (b : ℝ) + 2) * (t + L / 2) / L)) / 2) := by
          rw [hsq, hprod _ _, harg1, harg2]
      _ = _ := by ring
  simp_rw [hsub]
  rw [intervalIntegral.integral_const_mul]
  -- Helper: `∫_{-L/2}^{L/2} cos(π * m * (t + L/2) / L) dt = 0` for nonzero integer `m`:
  have hcos_int : ∀ m : ℤ, m ≠ 0 →
      ∫ t in (-L / 2)..(L / 2), Real.cos (Real.pi * (m : ℝ) * (t + L / 2) / L) = 0 := by
    intro m hm
    have hm_ne : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
    set ω : ℝ := Real.pi * (m : ℝ) / L
    have hω_ne : ω ≠ 0 := by
      dsimp only [ω]
      exact div_ne_zero (mul_ne_zero Real.pi_pos.ne' hm_ne) hL.ne'
    have hderiv : ∀ t ∈ Set.uIcc (-L / 2) (L / 2),
        HasDerivAt (fun s => Real.sin (ω * (s + L / 2)) / ω)
          (Real.cos (Real.pi * (m : ℝ) * (t + L / 2) / L)) t := fun t _ => by
      have h1 : HasDerivAt (fun s : ℝ => ω * (s + L / 2)) ω t := by
        simpa using ((hasDerivAt_id t).add_const (L / 2)).const_mul ω
      have h2 := (Real.hasDerivAt_sin (ω * (t + L / 2))).comp t h1
      have h3 := h2.div_const ω
      have heq1 : Real.cos (ω * (t + L / 2)) * ω / ω =
          Real.cos (Real.pi * (m : ℝ) * (t + L / 2) / L) := by
        rw [mul_div_cancel_right₀ _ hω_ne]
        congr 1; dsimp only [ω]; ring
      rwa [heq1] at h3
    have hcont : Continuous (fun t : ℝ => Real.cos (Real.pi * (m : ℝ) * (t + L / 2) / L)) :=
      Real.continuous_cos.comp
        ((continuous_const.mul (continuous_id.add continuous_const)).div_const L)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
    have htop : ω * (L / 2 + L / 2) = (m : ℝ) * Real.pi := by
      dsimp only [ω]; field_simp [hL.ne']; ring
    have hbot : ω * (-L / 2 + L / 2) = 0 := by ring
    rw [htop, hbot, Real.sin_int_mul_pi, Real.sin_zero, zero_div, sub_self]
  have hcont1 : Continuous (fun t : ℝ =>
    Real.cos (Real.pi * ((a : ℝ) - (b : ℝ)) * (t + L / 2) / L)) :=
    Real.continuous_cos.comp
      ((continuous_const.mul (continuous_id.add continuous_const)).div_const L)
  have hcont2 : Continuous
      (fun t : ℝ => Real.cos (Real.pi * ((a : ℝ) + (b : ℝ) + 2) * (t + L / 2) / L)) :=
    Real.continuous_cos.comp
      ((continuous_const.mul (continuous_id.add continuous_const)).div_const L)
  rw [intervalIntegral.integral_sub (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _)]
  have hsum_zero : ∫ t in (-L / 2)..(L / 2),
      Real.cos (Real.pi * ((a : ℝ) + (b : ℝ) + 2) * (t + L / 2) / L) = 0 := by
    have hm : ((a + b + 2 : ℕ) : ℤ) ≠ 0 := by positivity
    simpa [Nat.cast_add, Int.cast_add] using hcos_int ((a + b + 2 : ℕ) : ℤ) hm
  rw [hsum_zero, sub_zero]
  by_cases hab : a = b
  · subst hab
    simp only [sub_self, mul_zero, zero_mul, zero_div, Real.cos_zero,
      intervalIntegral.integral_const, smul_eq_mul, mul_one, ↓reduceIte]
    field_simp [hL.ne']; ring
  · simp only [hab, ↓reduceIte]
    have hm : ((a : ℤ) - (b : ℤ)) ≠ 0 := sub_ne_zero.mpr (Int.ofNat_inj.ne.mpr hab)
    have hdiff_zero : ∫ t in (-L / 2)..(L / 2),
        Real.cos (Real.pi * ((a : ℝ) - (b : ℝ)) * (t + L / 2) / L) = 0 := by
      simpa [Int.cast_sub] using hcos_int ((a : ℤ) - (b : ℤ)) hm
    rw [hdiff_zero, mul_zero]

/-- Exact 1D second-derivative eigenfunction equation for `dirSine1D L k`:
`(dirSine1D L k)''(t) = -(π (k + 1) / L)² * dirSine1D L k t`. -/
lemma dirSine1D_hasDerivAt_first (L : ℝ) (k : ℕ) (t : ℝ) :
    HasDerivAt (dirSine1D L k)
      (Real.sqrt (2 / L) * (Real.pi * ((k : ℝ) + 1) / L) *
        Real.cos (Real.pi * ((k : ℝ) + 1) * (t + L / 2) / L)) t := by
  unfold dirSine1D
  have harg : HasDerivAt (fun s : ℝ => Real.pi * ((k : ℝ) + 1) * (s + L / 2) / L)
      (Real.pi * ((k : ℝ) + 1) / L) t := by
    have h1 : HasDerivAt (fun s : ℝ => Real.pi * ((k : ℝ) + 1) * (s + L / 2))
        (Real.pi * ((k : ℝ) + 1)) t := by
      simpa using ((hasDerivAt_id t).add_const (L / 2)).const_mul (Real.pi * ((k : ℝ) + 1))
    exact h1.div_const L
  have h2 := ((Real.hasDerivAt_sin _).comp t harg).const_mul (Real.sqrt (2 / L))
  refine h2.congr_deriv (by ring)

lemma dirSine1D_hasDerivAt_second (L : ℝ) (k : ℕ) (t : ℝ) :
    HasDerivAt (deriv (dirSine1D L k))
      (-((Real.pi * ((k : ℝ) + 1) / L) ^ 2) * dirSine1D L k t) t := by
  have hfun : deriv (dirSine1D L k) = fun s =>
      Real.sqrt (2 / L) * (Real.pi * ((k : ℝ) + 1) / L) *
        Real.cos (Real.pi * ((k : ℝ) + 1) * (s + L / 2) / L) :=
    funext fun s => (dirSine1D_hasDerivAt_first L k s).deriv
  rw [hfun]
  have harg : HasDerivAt (fun s : ℝ => Real.pi * ((k : ℝ) + 1) * (s + L / 2) / L)
      (Real.pi * ((k : ℝ) + 1) / L) t := by
    have h1 : HasDerivAt (fun s : ℝ => Real.pi * ((k : ℝ) + 1) * (s + L / 2))
        (Real.pi * ((k : ℝ) + 1)) t := by
      simpa using ((hasDerivAt_id t).add_const (L / 2)).const_mul (Real.pi * ((k : ℝ) + 1))
    exact h1.div_const L
  have h2 := ((Real.hasDerivAt_cos _).comp t harg).const_mul
    (Real.sqrt (2 / L) * (Real.pi * ((k : ℝ) + 1) / L))
  unfold dirSine1D
  refine h2.congr_deriv (by ring)

/-- Exact 3D Dirichlet Laplacian eigenvalue identity:
`laplacianR (dirSine3D L n) x = -(dirEig3D L n) * dirSine3D L n x`. -/
lemma laplacianR_dirSine3D (L : ℝ) (n : Fin 3 → ℕ) (x : R3) :
    laplacianR (dirSine3D L n) x = -(dirEig3D L n) * dirSine3D L n x := by
  have hd_shift : ∀ (k : ℕ) (a : ℝ),
      HasDerivAt (fun t : ℝ => dirSine1D L k (a + t)) (deriv (dirSine1D L k) a) 0 := fun k a => by
    have hadd : HasDerivAt (fun t : ℝ => a + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add a
    have h1 : HasDerivAt (dirSine1D L k) (deriv (dirSine1D L k) a) (a + 0) := by
      simpa using ((dirSine1D_contDiff L k).differentiable (by simp) a).hasDerivAt
    exact (h1.comp (0 : ℝ) hadd).congr_deriv (mul_one _)
  have hd2_shift : ∀ (k : ℕ) (a : ℝ),
      HasDerivAt (fun t : ℝ => deriv (dirSine1D L k) (a + t))
        (-((Real.pi * ((k : ℝ) + 1) / L) ^ 2) * dirSine1D L k a) 0 := fun k a => by
    have hadd : HasDerivAt (fun t : ℝ => a + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add a
    have h1 := dirSine1D_hasDerivAt_second L k (a + 0)
    exact (h1.comp (0 : ℝ) hadd).congr_deriv (by rw [add_zero, mul_one])
  have hdir1 : ∀ j : Fin 3, dirDerivR b3 j (dirSine3D L n) = fun y =>
      match j with
      | 0 => deriv (dirSine1D L (n 0)) (y 0) * dirSine1D L (n 1) (y 1) * dirSine1D L (n 2) (y 2)
      | 1 => dirSine1D L (n 0) (y 0) * deriv (dirSine1D L (n 1)) (y 1) * dirSine1D L (n 2) (y 2)
      | 2 => dirSine1D L (n 0) (y 0) * dirSine1D L (n 1) (y 1) *
        deriv (dirSine1D L (n 2)) (y 2) := by
    intro j; ext y
    have hline : HasDerivAt (fun t : ℝ => y + t • b3 j) (b3 j) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b3 j)).const_add y
    have hfd0 : HasFDerivAt (dirSine3D L n) (fderiv ℝ (dirSine3D L n) (y + (0 : ℝ) • b3 j))
        (y + (0 : ℝ) • b3 j) := by
      simpa using ((dirSine3D_contDiff L n).differentiable (by simp) y).hasFDerivAt
    have hfd := hfd0.comp_hasDerivAt (0 : ℝ) hline
    unfold dirDerivR
    match j with
    | 0 =>
      have hfun : (fun t : ℝ => dirSine3D L n (y + t • b3 0)) =
          fun t => dirSine1D L (n 0) (y 0 + t) * dirSine1D L (n 1) (y 1) *
            dirSine1D L (n 2) (y 2) := funext fun t => by
        unfold dirSine3D; simp [b3, EuclideanSpace.basisFun_apply]
      have hcomp := ((hd_shift (n 0) (y 0)).mul_const (dirSine1D L (n 1) (y 1))).mul_const
        (dirSine1D L (n 2) (y 2))
      rw [← hfun] at hcomp
      simpa using hfd.unique hcomp
    | 1 =>
      have hfun : (fun t : ℝ => dirSine3D L n (y + t • b3 1)) =
          fun t => dirSine1D L (n 0) (y 0) * dirSine1D L (n 1) (y 1 + t) *
            dirSine1D L (n 2) (y 2) := funext fun t => by
        unfold dirSine3D; simp [b3, EuclideanSpace.basisFun_apply]
      have hcomp := ((hd_shift (n 1) (y 1)).const_mul (dirSine1D L (n 0) (y 0))).mul_const
        (dirSine1D L (n 2) (y 2))
      rw [← hfun] at hcomp
      simpa using hfd.unique hcomp
    | 2 =>
      have hfun : (fun t : ℝ => dirSine3D L n (y + t • b3 2)) =
          fun t => dirSine1D L (n 0) (y 0) * dirSine1D L (n 1) (y 1) *
            dirSine1D L (n 2) (y 2 + t) := funext fun t => by
        unfold dirSine3D; simp [b3, EuclideanSpace.basisFun_apply]
      have hcomp := (hd_shift (n 2) (y 2)).const_mul
        (dirSine1D L (n 0) (y 0) * dirSine1D L (n 1) (y 1))
      rw [← hfun] at hcomp
      simpa using hfd.unique hcomp
  have hdir2 : ∀ j : Fin 3, dirDerivR b3 j (dirDerivR b3 j (dirSine3D L n)) x =
      -((Real.pi * ((n j : ℝ) + 1) / L) ^ 2) * dirSine3D L n x := by
    intro j
    have hline : HasDerivAt (fun t : ℝ => x + t • b3 j) (b3 j) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b3 j)).const_add x
    have hfd_cd : ContDiff ℝ 1 (dirDerivR b3 j (dirSine3D L n)) := by
      unfold dirDerivR
      exact (ContinuousLinearMap.apply ℝ ℝ (b3 j)).contDiff.comp
        ((dirSine3D_contDiff L n).fderiv_right (by simp))
    have hfd0 : HasFDerivAt (dirDerivR b3 j (dirSine3D L n))
        (fderiv ℝ (dirDerivR b3 j (dirSine3D L n)) (x + (0 : ℝ) • b3 j))
        (x + (0 : ℝ) • b3 j) := by
      simpa using (hfd_cd.differentiable (by norm_num) x).hasFDerivAt
    have hfd := hfd0.comp_hasDerivAt (0 : ℝ) hline
    unfold dirDerivR
    match j with
    | 0 =>
      have hfun : (fun t : ℝ => dirDerivR b3 0 (dirSine3D L n) (x + t • b3 0)) =
          fun t => deriv (dirSine1D L (n 0)) (x 0 + t) *
            dirSine1D L (n 1) (x 1) * dirSine1D L (n 2) (x 2) := funext fun t => by
        rw [hdir1 0]; simp [b3, EuclideanSpace.basisFun_apply]
      have hcomp : HasDerivAt (fun t : ℝ => deriv (dirSine1D L (n 0)) (x 0 + t) *
          dirSine1D L (n 1) (x 1) * dirSine1D L (n 2) (x 2))
          (-((Real.pi * ((n 0 : ℝ) + 1) / L) ^ 2) * dirSine3D L n x) 0 :=
        (((hd2_shift (n 0) (x 0)).mul_const (dirSine1D L (n 1) (x 1))).mul_const
          (dirSine1D L (n 2) (x 2))).congr_deriv (by unfold dirSine3D; ring)
      rw [← hfun] at hcomp
      have heq := hfd.unique hcomp
      simp only [zero_smul, add_zero] at heq
      exact heq
    | 1 =>
      have hfun : (fun t : ℝ => dirDerivR b3 1 (dirSine3D L n) (x + t • b3 1)) =
          fun t => dirSine1D L (n 0) (x 0) *
            deriv (dirSine1D L (n 1)) (x 1 + t) * dirSine1D L (n 2) (x 2) := funext fun t => by
        rw [hdir1 1]; simp [b3, EuclideanSpace.basisFun_apply]
      have hcomp : HasDerivAt (fun t : ℝ => dirSine1D L (n 0) (x 0) *
          deriv (dirSine1D L (n 1)) (x 1 + t) * dirSine1D L (n 2) (x 2))
          (-((Real.pi * ((n 1 : ℝ) + 1) / L) ^ 2) * dirSine3D L n x) 0 :=
        (((hd2_shift (n 1) (x 1)).const_mul (dirSine1D L (n 0) (x 0))).mul_const
          (dirSine1D L (n 2) (x 2))).congr_deriv (by unfold dirSine3D; ring)
      rw [← hfun] at hcomp
      have heq := hfd.unique hcomp
      simp only [zero_smul, add_zero] at heq
      exact heq
    | 2 =>
      have hfun : (fun t : ℝ => dirDerivR b3 2 (dirSine3D L n) (x + t • b3 2)) =
          fun t => dirSine1D L (n 0) (x 0) *
            dirSine1D L (n 1) (x 1) * deriv (dirSine1D L (n 2)) (x 2 + t) := funext fun t => by
        rw [hdir1 2]; simp [b3, EuclideanSpace.basisFun_apply]
      have hcomp : HasDerivAt (fun t : ℝ => dirSine1D L (n 0) (x 0) *
          dirSine1D L (n 1) (x 1) * deriv (dirSine1D L (n 2)) (x 2 + t))
          (-((Real.pi * ((n 2 : ℝ) + 1) / L) ^ 2) * dirSine3D L n x) 0 :=
        ((hd2_shift (n 2) (x 2)).const_mul
          (dirSine1D L (n 0) (x 0) * dirSine1D L (n 1) (x 1))).congr_deriv
            (by unfold dirSine3D; ring)
      rw [← hfun] at hcomp
      have heq := hfd.unique hcomp
      simp only [zero_smul, add_zero] at heq
      exact heq
  unfold laplacianR
  rw [Fin.sum_univ_three, hdir2 0, hdir2 1, hdir2 2]
  unfold dirEig3D
  ring

/-- 3D Dirichlet sine coefficient `c_n(f) = ∫_{Q_L} f(x) dirSine3D L n x dx`. -/
def dirSineCoeff (L : ℝ) (f : R3 → ℝ) (n : Fin 3 → ℕ) : ℝ :=
  ∫ x in boxSetND b3 L, f x * dirSine3D L n x

/-- 3D Dirichlet sine orthonormality on `Q_L`:
`∫_{Q_L} dirSine3D L n x * dirSine3D L m x dx = if n = m then 1 else 0`. -/
lemma integral_dirSine3D_mul {L : ℝ} (hL : 0 < L) (n m : Fin 3 → ℕ) :
    ∫ x in boxSetND b3 L, dirSine3D L n x * dirSine3D L m x = if n = m then 1 else 0 := by
  have hprod_eq : (fun x : R3 => dirSine3D L n x * dirSine3D L m x) =
      fun x => (dirSine1D L (n 0) (x 0) * dirSine1D L (m 0) (x 0)) *
        (dirSine1D L (n 1) (x 1) * dirSine1D L (m 1) (x 1)) *
        (dirSine1D L (n 2) (x 2) * dirSine1D L (m 2) (x 2)) := funext fun x => by
    unfold dirSine3D; ring
  rw [hprod_eq]
  -- Pull back `boxSetND b3 L` to the product cube `∏ j : Fin 3, Ioc (-L/2) (L/2)`:
  let e : (Fin 3 → ℝ) ≃ᵐ R3 := MeasurableEquiv.toLp 2 (Fin 3 → ℝ)
  have hmp : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (Fin 3)
  let piBox : Set (Fin 3 → ℝ) := Set.univ.pi (fun _ : Fin 3 => Set.Ioc (-L / 2) (L / 2))
  have himg : e ⁻¹' boxSetND b3 L = piBox := by
    ext t
    simp only [Set.mem_preimage, boxSetND, piBox, Set.mem_univ_pi, Set.mem_Ioc, e,
      MeasurableEquiv.toLp_apply, Set.mem_ofPred_eq]
    refine forall_congr' fun j => ?_
    rw [sl_inner_b3 j]
  have hset : ∫ x in boxSetND b3 L,
      (dirSine1D L (n 0) (x 0) * dirSine1D L (m 0) (x 0)) *
      (dirSine1D L (n 1) (x 1) * dirSine1D L (m 1) (x 1)) *
      (dirSine1D L (n 2) (x 2) * dirSine1D L (m 2) (x 2)) =
      ∫ t in piBox,
        (dirSine1D L (n 0) (t 0) * dirSine1D L (m 0) (t 0)) *
        (dirSine1D L (n 1) (t 1) * dirSine1D L (m 1) (t 1)) *
        (dirSine1D L (n 2) (t 2) * dirSine1D L (m 2) (t 2)) := by
    rw [← himg]
    exact (hmp.setIntegral_preimage_emb e.measurableEmbedding _ _).symm
  rw [hset]
  -- Product integral on `Set.univ.pi`:
  have hpi : ∫ t in piBox,
      ∏ j : Fin 3, (dirSine1D L (n j) (t j) * dirSine1D L (m j) (t j)) =
      ∏ j : Fin 3, ∫ s in Set.Ioc (-L / 2) (L / 2),
        dirSine1D L (n j) s * dirSine1D L (m j) s := by
    rw [← integral_indicator (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)]
    have hind : ∀ t : Fin 3 → ℝ,
        piBox.indicator
          (fun u => ∏ j : Fin 3, dirSine1D L (n j) (u j) * dirSine1D L (m j) (u j)) t =
        ∏ j : Fin 3, (Set.Ioc (-L / 2) (L / 2)).indicator
          (fun s => dirSine1D L (n j) s * dirSine1D L (m j) s) (t j) := fun t => by
      by_cases ht : t ∈ piBox
      · rw [Set.indicator_of_mem ht]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [Set.indicator_of_mem (show t j ∈ Set.Ioc (-L / 2) (L / 2) from
          ht j (Set.mem_univ j))]
      · rw [Set.indicator_of_notMem ht]
        simp only [piBox, Set.mem_univ_pi, not_forall] at ht
        obtain ⟨j, hj⟩ := ht
        exact (Finset.prod_eq_zero (Finset.mem_univ j) (Set.indicator_of_notMem hj _)).symm
    have hind_fn : piBox.indicator
        (fun u => ∏ j : Fin 3, dirSine1D L (n j) (u j) * dirSine1D L (m j) (u j)) =
        fun t => ∏ j : Fin 3, (Set.Ioc (-L / 2) (L / 2)).indicator
          (fun s => dirSine1D L (n j) s * dirSine1D L (m j) s) (t j) := funext hind
    rw [hind_fn, integral_fintype_prod_volume_eq_prod
      (f := fun j s => (Set.Ioc (-L / 2) (L / 2)).indicator
        (fun r => dirSine1D L (n j) r * dirSine1D L (m j) r) s)]
    refine Finset.prod_congr rfl fun j _ => integral_indicator measurableSet_Ioc
  have hfin3 : (fun t : Fin 3 → ℝ =>
      (dirSine1D L (n 0) (t 0) * dirSine1D L (m 0) (t 0)) *
      (dirSine1D L (n 1) (t 1) * dirSine1D L (m 1) (t 1)) *
      (dirSine1D L (n 2) (t 2) * dirSine1D L (m 2) (t 2))) =
      fun t => ∏ j : Fin 3, (dirSine1D L (n j) (t j) * dirSine1D L (m j) (t j)) :=
        funext fun t => by
    rw [Fin.prod_univ_three]
  rw [hfin3, hpi]
  have h1d : ∀ j : Fin 3,
      ∫ s in Set.Ioc (-L / 2) (L / 2), dirSine1D L (n j) s * dirSine1D L (m j) s =
        if n j = m j then 1 else 0 := fun j => by
    rw [← intervalIntegral.integral_of_le (by linarith)]
    exact integral_dirSine1D_mul hL (n j) (m j)
  simp_rw [h1d]
  by_cases hnm : n = m
  · subst hnm; simp
  · simp only [hnm, ↓reduceIte]
    have hex : ∃ j : Fin 3, n j ≠ m j := by
      by_contra hall; push Not at hall; exact hnm (funext hall)
    obtain ⟨j, hj⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

/-- Sign `±1` of a boolean octant coordinate. -/
private def octSign (b : Bool) : ℝ := if b then 1 else -1

private lemma octSign_sq (b : Bool) : octSign b ^ 2 = 1 := by cases b <;> norm_num [octSign]

private lemma octSign_mul_self (b : Bool) : octSign b * octSign b = 1 := by
  cases b <;> norm_num [octSign]

/-- Measure-preserving reflection/translation mapping `(-L/2, L/2)³` onto the `σ`-th open octant
inside `(-L, L)³`. -/
private def octantMap (L : ℝ) (σ : Fin 3 → Bool) (x : R3) : R3 :=
  WithLp.toLp 2 (fun j => octSign (σ j) * (x j + L / 2))

/-- Inverse of `octantMap L σ` on `R3`: sends `y` back to `(σ_j * y_j - L/2)_j`. -/
private def octantMapInv (L : ℝ) (σ : Fin 3 → Bool) (y : R3) : R3 :=
  WithLp.toLp 2 (fun j => octSign (σ j) * y j - L / 2)

private lemma octantMap_left_inv (L : ℝ) (σ : Fin 3 → Bool) (x : R3) :
    octantMapInv L σ (octantMap L σ x) = x := by
  ext j
  simp only [octantMapInv, octantMap, WithLp.ofLp_toLp]
  have h := octSign_mul_self (σ j)
  rw [← mul_assoc, h, one_mul]; ring

private lemma octantMap_right_inv (L : ℝ) (σ : Fin 3 → Bool) (y : R3) :
    octantMap L σ (octantMapInv L σ y) = y := by
  ext j
  simp only [octantMapInv, octantMap, WithLp.ofLp_toLp]
  have h := octSign_mul_self (σ j)
  rw [sub_add_cancel, ← mul_assoc, h, one_mul]

private lemma octantMap_measurePreserving (L : ℝ) (σ : Fin 3 → Bool) :
    MeasurePreserving (octantMap L σ) (volume : Measure R3) (volume : Measure R3) := by
  -- Express as `toLp ∘ (fun t j => octSign (σ j) * (t j + L / 2)) ∘ ofLp`:
  let g : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun t j => octSign (σ j) * (t j + L / 2)
  have hg_mp : MeasurePreserving g (volume : Measure (Fin 3 → ℝ)) (volume : Measure (Fin 3 → ℝ))
    := by
    have h1d : ∀ j : Fin 3, MeasurePreserving (fun s : ℝ => octSign (σ j) * (s + L / 2))
        volume volume := fun j => by
      have htr : MeasurePreserving (fun s : ℝ => s + L / 2) volume volume :=
        measurePreserving_add_right volume (L / 2)
      cases hσ : σ j
      · have hneg : (fun s : ℝ => octSign false * (s + L / 2)) = (fun s => -s) ∘ (fun s =>
        s + L / 2) :=
          funext fun s => by simp [octSign]
        rw [hneg]
        exact (Measure.measurePreserving_neg volume).comp htr
      · have hid : (fun s : ℝ => octSign true * (s + L / 2)) = fun s => s + L / 2 :=
          funext fun s => by simp [octSign]
        rw [hid]; exact htr
    exact volume_preserving_pi h1d
  have hcomp : octantMap L σ = (WithLp.toLp 2) ∘ g ∘ (WithLp.ofLp (p := 2)) := rfl
  rw [hcomp]
  exact (PiLp.volume_preserving_toLp (Fin 3)).comp
    (hg_mp.comp (PiLp.volume_preserving_ofLp (Fin 3)))

/-- Open cube `(-L/2, L/2)³`. -/
private def openBox3 (L : ℝ) : Set R3 :=
  {x : R3 | ∀ j : Fin 3, x j ∈ Set.Ioo (-L / 2) (L / 2)}

/-- Open `σ`-th octant inside `(-L, L)³`. -/
private def openOctant3 (L : ℝ) (σ : Fin 3 → Bool) : Set R3 :=
  {y : R3 | ∀ j : Fin 3, y j ∈ if σ j then Set.Ioo (0 : ℝ) L else Set.Ioo (-L) 0}

private lemma measurableSet_openBox3 (L : ℝ) : MeasurableSet (openBox3 L) := by
  have h : openBox3 L = ⋂ j : Fin 3, (fun x : R3 => x j) ⁻¹' Set.Ioo (-L / 2) (L / 2) := by
    ext x; simp [openBox3]
  rw [h]
  exact MeasurableSet.iInter fun j =>
    measurableSet_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable

private lemma measurableSet_openOctant3 (L : ℝ) (σ : Fin 3 → Bool) :
    MeasurableSet (openOctant3 L σ) := by
  have h : openOctant3 L σ =
      ⋂ j : Fin 3, (fun y : R3 => y j) ⁻¹' (if σ j then Set.Ioo (0 : ℝ) L else Set.Ioo (-L) 0) := by
    ext y; simp [openOctant3]
  rw [h]
  exact MeasurableSet.iInter fun j => by
    cases σ j <;> exact measurableSet_Ioo.preimage
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable

private lemma openBox3_ae_eq_boxSetND {L : ℝ} (_hL : 0 < L) :
    (openBox3 L : Set R3) =ᵐ[volume] boxSetND b3 L := by
  have hsub : openBox3 L ⊆ boxSetND b3 L := fun x hx j => by
    have hcoord : ⟪b3 j, x⟫ = x j := by simp [b3, EuclideanSpace.inner_single_left]
    rw [hcoord]; exact ⟨(hx j).1, (hx j).2.le⟩
  have hdiff : boxSetND b3 L \ openBox3 L ⊆ ⋃ j : Fin 3, {x : R3 | x j = L / 2} := by
    intro x ⟨hbox, hnot⟩
    simp only [openBox3, Set.mem_ofPred_eq, not_forall] at hnot
    obtain ⟨j, hj⟩ := hnot
    have hxj := hbox j
    have hcoord : ⟪b3 j, x⟫ = x j := by simp [b3, EuclideanSpace.inner_single_left]
    rw [hcoord] at hxj
    refine Set.mem_iUnion.mpr ⟨j, ?_⟩
    simp only [Set.mem_ofPred_eq]
    have hlt : ¬ x j < L / 2 := fun h => hj ⟨hxj.1, h⟩
    linarith [hxj.2]
  have hnull : volume (⋃ j : Fin 3, {x : R3 | x j = L / 2}) = 0 := by
    refine measure_iUnion_null fun j => ?_
    have hplane : {x : R3 | x j = L / 2} =
        ((EuclideanSpace.proj (𝕜 := ℝ) j) ⁻¹' {L / 2}) := rfl
    rw [hplane]
    -- Map via `WithLp.ofLp` to `Fin 3 → ℝ`, where a single coordinate hyperplane has measure 0:
    let e := MeasurableEquiv.toLp 2 (Fin 3 → ℝ)
    have hmp : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (Fin 3)
    have hpre : e ⁻¹' ((EuclideanSpace.proj (𝕜 := ℝ) j) ⁻¹' {L / 2}) =
        Set.univ.pi (fun i => if i = j then ({L / 2} : Set ℝ) else Set.univ) := by
      ext t; simp [e]
    rw [← hmp.measure_preimage (measurableSet_singleton _ |>.preimage
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable).nullMeasurableSet, hpre,
      volume_pi_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  exact MeasureTheory.ae_eq_set.mpr
    ⟨by rw [Set.sdiff_eq_empty.mpr hsub]; simp, measure_mono_null hdiff hnull⟩

private lemma iUnion_openOctant3_ae_eq_box2L {L : ℝ} (hL : 0 < L) :
    (⋃ σ : Fin 3 → Bool, openOctant3 L σ) =ᵐ[volume] boxSet b3 (2 * L) := by
  have hsub : (⋃ σ : Fin 3 → Bool, openOctant3 L σ) ⊆ boxSet b3 (2 * L) := by
    intro y hy j
    obtain ⟨σ, hσ⟩ := Set.mem_iUnion.mp hy
    have hcoord : ⟪b3 j, y⟫ = y j := sl_inner_b3 j y
    rw [hcoord]
    have h := hσ j
    cases hbj : σ j <;> simp only [hbj, ↓reduceIte, Bool.false_eq_true] at h
    · exact ⟨by linarith [h.1], by linarith [h.2]⟩
    · exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hdiff : boxSet b3 (2 * L) \ (⋃ σ : Fin 3 → Bool, openOctant3 L σ) ⊆
      (⋃ j : Fin 3, {y : R3 | y j = 0}) ∪ (⋃ j : Fin 3, {y : R3 | y j = L}) := by
    intro y ⟨hbox, hnot⟩
    by_contra hmem
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists] at hmem
    let σ : Fin 3 → Bool := fun j => decide (0 < y j)
    apply hnot
    refine Set.mem_iUnion.mpr ⟨σ, fun j => ?_⟩
    have hcoord : ⟪b3 j, y⟫ = y j := sl_inner_b3 j y
    have hj := hbox j; rw [hcoord] at hj
    have hne0 := hmem.1 j
    have hneL := hmem.2 j
    by_cases hpos : 0 < y j
    · simp only [σ, hpos, decide_true, ↓reduceIte]
      exact ⟨hpos, lt_of_le_of_ne (by linarith [hj.2]) hneL⟩
    · simp only [σ, hpos, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by linarith [hj.1], lt_of_le_of_ne (not_lt.mp hpos) hne0⟩
  have hplane_null : ∀ (c : ℝ) (j : Fin 3), volume {y : R3 | y j = c} = 0 := fun c j => by
    let e := MeasurableEquiv.toLp 2 (Fin 3 → ℝ)
    have hmp : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (Fin 3)
    have hpre : e ⁻¹' {y : R3 | y j = c} =
        Set.univ.pi (fun i => if i = j then ({c} : Set ℝ) else Set.univ) := by
      ext t; simp [e]
    have hm : MeasurableSet {y : R3 | y j = c} :=
      (measurableSet_singleton c).preimage (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable
    rw [← hmp.measure_preimage hm.nullMeasurableSet, hpre, volume_pi_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  have hnull : volume ((⋃ j : Fin 3, {y : R3 | y j = 0}) ∪ (⋃ j : Fin 3, {y : R3 | y j = L})) = 0 :=
    measure_union_null (measure_iUnion_null (hplane_null 0)) (measure_iUnion_null (hplane_null L))
  exact MeasureTheory.ae_eq_set.mpr
    ⟨by rw [Set.sdiff_eq_empty.mpr hsub]; simp, measure_mono_null hdiff hnull⟩

/-- Triply-odd extension of `f : R3 → ℝ` from `(-L/2, L/2]³` to `(-L, L]³`. -/
private def oddExt3D (L : ℝ) (f : R3 → ℝ) (y : R3) : ℂ :=
  (((∏ j : Fin 3, if 0 < y j then (1 : ℝ) else -1) *
    f (WithLp.toLp 2 (fun j => |y j| - L / 2))) : ℂ)

private lemma oddExt3D_octantMap {L : ℝ} (f : R3 → ℝ) (σ : Fin 3 → Bool) {x : R3}
    (hx : x ∈ openBox3 L) :
    oddExt3D L f (octantMap L σ x) = ((∏ j : Fin 3, octSign (σ j)) * f x : ℝ) := by
  unfold oddExt3D octantMap
  have hpos : ∀ j : Fin 3, 0 < x j + L / 2 := fun j => by linarith [(hx j).1]
  have hsgn : ∀ j : Fin 3, (if 0 < octSign (σ j) * (x j + L / 2) then (1 : ℝ) else -1) =
      octSign (σ j) := fun j => by
    cases σ j <;> simp only [octSign, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul] <;>
      split_ifs <;> linarith [hpos j]
  have habs : WithLp.toLp 2 (fun j : Fin 3 => |octSign (σ j) * (x j + L / 2)| - L / 2) = x := by
    ext j
    simp only [abs_mul]
    have h1 : |octSign (σ j)| = 1 := by cases σ j <;> simp [octSign]
    rw [h1, one_mul, abs_of_pos (hpos j)]
    ring
  rw [← Complex.ofReal_mul]
  congr 1
  rw [Finset.prod_congr rfl fun j _ => hsgn j, habs]

/-- Helper: `mFourier (-k)` evaluated on `torusToBox b3 (2 * L) τ` expressed via `y = torusToBox`.
-/
private lemma mFourier_neg_eq_exp_torusToBox {L : ℝ} (hL : 0 < L) (k : Fin 3 → ℤ)
    (τ : UnitAddTorus (Fin 3)) :
    UnitAddTorus.mFourier (-k) τ =
      ∏ j : Fin 3, Complex.exp (-(Real.pi : ℂ) * Complex.I * (k j : ℂ) *
        ((torusToBox b3 (2 * L) τ) j : ℂ) / (L : ℂ)) := by
  have heq_τ : ∀ j : Fin 3,
      τ j = (((UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (-1 / 2 : ℝ)) τ).1 j : ℝ) :
        AddCircle (1 : ℝ)) := fun _ => by simp
  have hcoord : ∀ j : Fin 3,
      (torusToBox b3 (2 * L) τ) j =
        2 * L * (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (-1 / 2 : ℝ)) τ).1 j :=
          fun j => by
    unfold torusToBox
    have h1 : ⟪b3 j, b3.repr.symm (WithLp.toLp 2 (fun i =>
        2 * L * (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (-1 / 2 : ℝ)) τ).1 i))⟫ =
        2 * L * (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (-1 / 2 : ℝ)) τ).1 j := by
      rw [← b3.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]
    simpa [b3, EuclideanSpace.inner_single_left] using h1
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.neg_apply]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [heq_τ j, fourier_coe_apply, hcoord j]
  congr 1
  have hL_ne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  push_cast
  field_simp [hL_ne]

/-- Algebraic sum over all 8 octants `σ : Fin 3 → Bool`:
`∑_σ (∏_j octSign (σ j)) * ∏_j exp(-π i k_j octSign(σ j) (x_j + L/2) / L) = 8 i ∏_j sin(π k_j (x_j
+ L/2) / L)`. -/
private lemma sum_octant_exp_eq_sine {L : ℝ} (k : Fin 3 → ℤ) (x : R3) :
    ∑ σ : Fin 3 → Bool,
        ((∏ j : Fin 3, octSign (σ j) : ℝ) : ℂ) *
        ∏ j : Fin 3, Complex.exp (-(Real.pi : ℂ) * Complex.I * (k j : ℂ) *
          ((octSign (σ j) * (x j + L / 2) : ℝ) : ℂ) / (L : ℂ)) =
      (8 : ℂ) * Complex.I *
        ∏ j : Fin 3, (Real.sin (Real.pi * (k j : ℝ) * (x j + L / 2) / L) : ℂ) := by
  let g : Fin 3 → Bool → ℂ := fun j b =>
    (octSign b : ℂ) * Complex.exp (-(Real.pi : ℂ) * Complex.I * (k j : ℂ) *
      ((octSign b * (x j + L / 2) : ℝ) : ℂ) / (L : ℂ))
  have hlhs : ∑ σ : Fin 3 → Bool,
      ((∏ j : Fin 3, octSign (σ j) : ℝ) : ℂ) *
      ∏ j : Fin 3, Complex.exp (-(Real.pi : ℂ) * Complex.I * (k j : ℂ) *
        ((octSign (σ j) * (x j + L / 2) : ℝ) : ℂ) / (L : ℂ)) =
      ∑ σ : Fin 3 → Bool, ∏ j : Fin 3, g j (σ j) := by
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  rw [hlhs, ← Fintype.prod_sum g]
  have hfac : ∀ j : Fin 3, ∑ b : Bool, g j b =
      (-2 * Complex.I) * (Real.sin (Real.pi * (k j : ℝ) * (x j + L / 2) / L) : ℂ) := fun j => by
    rw [Fintype.sum_bool]
    dsimp only [g, octSign]
    simp only [↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul, Complex.ofReal_one,
      Complex.ofReal_neg]
    set θ : ℝ := Real.pi * (k j : ℝ) * (x j + L / 2) / L
    have hθ_c : (θ : ℂ) = (Real.pi : ℂ) * (k j : ℂ) * ((x j + L / 2 : ℝ) : ℂ) / (L : ℂ) := by
      dsimp only [θ]; push_cast; rfl
    have h1 : -(Real.pi : ℂ) * Complex.I * (k j : ℂ) * ((x j + L / 2 : ℝ) : ℂ) / (L : ℂ) =
        -(θ : ℂ) * Complex.I := by rw [hθ_c]; ring
    have h2 : -(Real.pi : ℂ) * Complex.I * (k j : ℂ) * -((x j + L / 2 : ℝ) : ℂ) / (L : ℂ) =
        (θ : ℂ) * Complex.I := by rw [hθ_c]; ring
    rw [h1, h2, Complex.ofReal_sin, Complex.sin]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    ring_nf
    rw [Complex.I_sq]
    ring
  simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hi3 : (-2 : ℂ) ^ 3 * Complex.I ^ 3 = 8 * Complex.I := by
    rw [show Complex.I ^ 3 = Complex.I ^ 2 * Complex.I by ring, Complex.I_sq]; ring
  rw [hi3]

/-- Pullback of `oddExt3D L f` to `L²(UnitAddTorus (Fin 3))` for any continuous `f : R3 → ℝ`. -/
private lemma oddExt_memLp {L : ℝ} (hL : 0 < L) (f : R3 → ℝ) (hf : Continuous f) :
    MemLp (fun τ : UnitAddTorus (Fin 3) => oddExt3D L f (torusToBox b3 (2 * L) τ))
      2 torusMeasure3 := by
  have hmeas_odd : Measurable (oddExt3D L f) := by
    unfold oddExt3D
    have hsgn : Measurable (fun y : R3 => ∏ j : Fin 3, if 0 < y j then (1 : ℝ) else -1) := by
      refine Finset.measurable_prod Finset.univ fun j _ => ?_
      exact Measurable.ite
        (measurableSet_Ioi.preimage (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable)
        measurable_const measurable_const
    have hfold : Measurable (fun y : R3 => WithLp.toLp 2 (fun j : Fin 3 => |y j| - L / 2)) :=
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurable.comp
        (measurable_pi_iff.mpr fun j =>
          ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.abs).sub measurable_const)
    exact (Complex.continuous_ofReal.measurable.comp hsgn).mul
      (Complex.continuous_ofReal.measurable.comp (hf.measurable.comp hfold))
  have hcomp_meas : Measurable (fun τ : UnitAddTorus (Fin 3) =>
    oddExt3D L f (torusToBox b3 (2 * L) τ)) :=
    hmeas_odd.comp (measurable_torusToBox b3 (2 * L))
  obtain ⟨M, hM⟩ := (isCompact_closedBox3 L).exists_bound_of_continuousOn hf.continuousOn
  refine MemLp.of_bound hcomp_meas.aestronglyMeasurable M (Filter.Eventually.of_forall fun τ => ?_)
  have hy := torusToBox_mem_boxSet b3 (by positivity : 0 < 2 * L) τ
  set y := torusToBox b3 (2 * L) τ
  have hfold_mem : WithLp.toLp 2 (fun j : Fin 3 => |y j| - L / 2) ∈ closedBox3 L := by
    refine sl_mem_closedBox3_of_coord fun j => ?_
    have hj := hy j; rw [sl_inner_b3 j] at hj
    have habs : |y j| ≤ L := abs_le.mpr ⟨by linarith [hj.1], by linarith [hj.2]⟩
    exact ⟨by linarith [abs_nonneg (y j)], by linarith⟩
  unfold oddExt3D
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have hprod_abs : |∏ j : Fin 3, if 0 < y j then (1 : ℝ) else -1| = 1 := by
    rw [Finset.abs_prod]
    exact Finset.prod_eq_one fun j _ => by split_ifs <;> norm_num
  rw [hprod_abs, one_mul]
  simpa [Real.norm_eq_abs] using hM _ hfold_mem

private def oddExtTorusLp {L : ℝ} (hL : 0 < L) (f : R3 → ℝ) (hf : Continuous f) :
    Lp ℂ 2 torusMeasure3 :=
  (oddExt_memLp hL f hf).toLp _

/-- Exact Fourier coefficient of `oddExtTorusLp` on `UnitAddTorus (Fin 3)`:
- Zero if any coordinate `k j = 0`;
- Equal to `(I / (2√2 * L^{3/2})) * (∏_j sign(k_j)) * dirSineCoeff L f n` when all `k j ≠ 0`! -/
private lemma mFourierCoeff_oddExtTorusLp {L : ℝ} (hL : 0 < L) (f : R3 → ℝ) (hf : Continuous f)
    (k : Fin 3 → ℤ) :
    UnitAddTorus.mFourierCoeff (oddExtTorusLp hL f hf) k =
      (Complex.I / (L : ℂ) ^ 3) *
        ∫ x in boxSetND b3 L,
          ((f x * ∏ j : Fin 3, Real.sin (Real.pi * (k j : ℝ) * (x j + L / 2) / L)) : ℂ) := by
  have hraw : UnitAddTorus.mFourierCoeff (oddExtTorusLp hL f hf) k =
      ∫ τ, UnitAddTorus.mFourier (-k) τ * oddExt3D L f (torusToBox b3 (2 *
        L) τ) ∂torusMeasure3 := by
    rw [UnitAddTorus.mFourierCoeff]
    refine integral_congr_ae ?_
    filter_upwards [(oddExt_memLp hL f hf).coeFn_toLp] with τ hτ
    rw [oddExtTorusLp, hτ, smul_eq_mul]
  rw [hraw]
  let G : R3 → ℂ := fun y =>
    (∏ j : Fin 3, Complex.exp (-(Real.pi : ℂ) * Complex.I * (k j : ℂ) * (y j : ℂ) / (L : ℂ))) *
      oddExt3D L f y
  have hG_eq : (fun τ => UnitAddTorus.mFourier (-k) τ * oddExt3D L f (torusToBox b3 (2 * L) τ)) =
      fun τ => G (torusToBox b3 (2 * L) τ) := funext fun τ => by
    dsimp only [G]; rw [mFourier_neg_eq_exp_torusToBox hL k τ]
  rw [hG_eq]
  have hG_meas : Measurable G := by
    dsimp only [G]
    have hexp : Measurable (fun y : R3 =>
        ∏ j : Fin 3, Complex.exp (-(Real.pi : ℂ) * Complex.I * (k j : ℂ) *
          (y j : ℂ) / (L : ℂ))) := by
      refine Finset.measurable_prod Finset.univ fun j _ => ?_
      exact Complex.continuous_exp.measurable.comp
        ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp
          (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable)).div_const _)
    have hodd : Measurable (oddExt3D L f) := by
      unfold oddExt3D
      have hsgn : Measurable (fun y : R3 => ∏ j : Fin 3, if 0 < y j then (1 : ℝ) else -1) :=
        Finset.measurable_prod Finset.univ fun j _ =>
          Measurable.ite (measurableSet_Ioi.preimage
            (EuclideanSpace.proj (𝕜 :=
              ℝ) j).continuous.measurable) measurable_const measurable_const
      have hfold : Measurable (fun y : R3 => WithLp.toLp 2 (fun j : Fin 3 => |y j| - L / 2)) :=
        (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurable.comp
          (measurable_pi_iff.mpr fun j =>
            ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.abs).sub measurable_const)
      exact (Complex.continuous_ofReal.measurable.comp hsgn).mul
        (Complex.continuous_ofReal.measurable.comp (hf.measurable.comp hfold))
    exact hexp.mul hodd
  rw [integral_torusToBox b3 (by positivity : 0 < 2 * L) hG_meas.aestronglyMeasurable]
  -- Split `boxSet b3 (2 * L)` into the 8 pairwise-disjoint open octants `openOctant3 L σ`:
  rw [← setIntegral_congr_set (iUnion_openOctant3_ae_eq_box2L hL)]
  have hdisj : Pairwise (Function.onFun Disjoint (openOctant3 L)) := by
    intro σ₁ σ₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro y h1 h2
    have hex : ∃ j : Fin 3, σ₁ j ≠ σ₂ j := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨j, hj⟩ := hex
    have hy1 := h1 j; have hy2 := h2 j
    cases hσ1 : σ₁ j <;> cases hσ2 : σ₂ j <;>
      simp only [hσ1, hσ2, Bool.false_eq_true, ↓reduceIte] at hy1 hy2 hj
    · exact absurd rfl hj
    · linarith [hy1.2, hy2.1]
    · linarith [hy1.1, hy2.2]
    · exact absurd rfl hj
  have hG_int : ∀ σ : Fin 3 → Bool, IntegrableOn G (openOctant3 L σ) volume := by
    intro σ
    obtain ⟨M, hM⟩ := (isCompact_closedBox3 L).exists_bound_of_continuousOn hf.continuousOn
    have hvol_lt : volume (openOctant3 L σ) < ⊤ := by
      refine lt_of_le_of_lt (measure_mono (t := boxSetND b3 (2 * L)) ?_) (by
        rw [volume_boxSetND b3 (by positivity : 0 < 2 * L)]
        exact ENNReal.ofReal_lt_top)
      intro y hy j
      rw [sl_inner_b3 j]
      have h := hy j
      cases hbj : σ j <;> simp only [hbj, ↓reduceIte, Bool.false_eq_true] at h <;>
        exact ⟨by linarith [h.1], by linarith [h.2]⟩
    have : IsFiniteMeasure (volume.restrict (openOctant3 L σ)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hvol_lt⟩
    refine Integrable.of_bound hG_meas.aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem (measurableSet_openOctant3 L σ)] with y hy
    dsimp only [G]
    rw [norm_mul, norm_prod]
    have hexp_one : ∏ j : Fin 3, ‖Complex.exp (-(Real.pi : ℂ) * Complex.I * (k j : ℂ) *
        (y j : ℂ) / (L : ℂ))‖ = 1 := by
      refine Finset.prod_eq_one fun j _ => ?_
      have harg : -(Real.pi : ℂ) * Complex.I * (k j : ℂ) * (y j : ℂ) / (L : ℂ) =
          ((-(Real.pi * (k j : ℝ) * y j / L) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [hexp_one, one_mul]
    have hfold_mem : WithLp.toLp 2 (fun j : Fin 3 => |y j| - L / 2) ∈ closedBox3 L := by
      refine sl_mem_closedBox3_of_coord fun j => ?_
      have hj := hy j
      have habs : |y j| ≤ L := by
        cases hbj : σ j <;> simp only [hbj, ↓reduceIte, Bool.false_eq_true] at hj
        · exact abs_le.mpr ⟨by linarith [hj.1], by linarith [hj.2]⟩
        · exact abs_le.mpr ⟨by linarith [hj.1], by linarith [hj.2]⟩
      exact ⟨by linarith [abs_nonneg (y j)], by linarith⟩
    unfold oddExt3D
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have hprod_abs : |∏ j : Fin 3, if 0 < y j then (1 : ℝ) else -1| = 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_eq_one fun j _ => by split_ifs <;> norm_num
    rw [hprod_abs, one_mul]
    simpa [Real.norm_eq_abs] using hM _ hfold_mem
  rw [setIntegral_iUnion_fintype_aux (fun σ => measurableSet_openOctant3 L σ) hdisj hG_int]
  -- Change of variable `y = octantMap L σ x` on each octant `σ`:
  have hoct_eq : ∀ σ : Fin 3 → Bool,
      ∫ y in openOctant3 L σ, G y =
        ∫ x in openBox3 L,
          ((f x : ℂ) * (((∏ j : Fin 3, octSign (σ j) : ℝ) : ℂ) *
            ∏ j : Fin 3, Complex.exp (-(Real.pi : ℂ) * Complex.I * (k j : ℂ) *
              ((octSign (σ j) * (x j + L / 2) : ℝ) : ℂ) / (L : ℂ)))) := by
    intro σ
    have hmp := octantMap_measurePreserving L σ
    let eσ : R3 ≃ᵐ R3 :=
      { toFun := octantMap L σ
        invFun := octantMapInv L σ
        left_inv := octantMap_left_inv L σ
        right_inv := octantMap_right_inv L σ
        measurable_toFun := hmp.measurable
        measurable_invFun := by
          unfold octantMapInv
          exact (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurable.comp
            (measurable_pi_iff.mpr fun j =>
              (measurable_const.mul (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable).sub
                measurable_const) }
    have hpre : octantMap L σ ⁻¹' openOctant3 L σ = openBox3 L := by
      ext x
      simp only [Set.mem_preimage, openOctant3, openBox3, Set.mem_ofPred_eq, octantMap]
      refine forall_congr' fun j => ?_
      cases σ j <;> simp only [octSign, Bool.false_eq_true, ↓reduceIte,
        Set.mem_Ioo, one_mul, neg_one_mul]
      · constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
      · constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    have hchg := hmp.setIntegral_preimage_emb eσ.measurableEmbedding G (openOctant3 L σ)
    rw [hpre] at hchg
    rw [← hchg]
    refine setIntegral_congr_fun (measurableSet_openBox3 L) fun x hx => ?_
    dsimp only [G]
    rw [oddExt3D_octantMap f σ hx]
    simp only [octantMap, WithLp.ofLp_toLp, Complex.ofReal_mul]
    ring
  simp_rw [hoct_eq]
  -- Pull finite sum over `σ : Fin 3 → Bool` inside the integral over `openBox3 L`:
  have hterm_int : ∀ σ : Fin 3 → Bool, IntegrableOn
      (fun x : R3 => (f x : ℂ) * (((∏ j : Fin 3, octSign (σ j) : ℝ) : ℂ) *
        ∏ j : Fin 3, Complex.exp (-(Real.pi : ℂ) * Complex.I * (k j : ℂ) *
          ((octSign (σ j) * (x j + L / 2) : ℝ) : ℂ) / (L : ℂ))))
      (openBox3 L) volume := fun σ => by
    have hcont : Continuous (fun x : R3 => (f x : ℂ) * (((∏ j : Fin 3, octSign (σ j) : ℝ) : ℂ) *
        ∏ j : Fin 3, Complex.exp (-(Real.pi : ℂ) * Complex.I * (k j : ℂ) *
          ((octSign (σ j) * (x j + L / 2) : ℝ) : ℂ) / (L : ℂ)))) := by
      refine (Complex.continuous_ofReal.comp hf).mul (continuous_const.mul ?_)
      refine sl_cont_finset_prod Finset.univ fun j _ => ?_
      exact Complex.continuous_exp.comp
        ((continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous).add
            continuous_const)))).div_const _)
    exact (integrableOn_boxSetND_of_continuousC b3 L hcont).mono_set
      (fun x hx j => by
        have hcoord : ⟪b3 j, x⟫ = x j := by simp [b3, EuclideanSpace.inner_single_left]
        rw [hcoord]; exact ⟨(hx j).1, (hx j).2.le⟩)
  rw [← sl_integral_finset_sum Finset.univ (fun σ _ => hterm_int σ)]
  have hsum_fn : (fun x : R3 => ∑ σ : Fin 3 → Bool,
      (f x : ℂ) * (((∏ j : Fin 3, octSign (σ j) : ℝ) : ℂ) *
        ∏ j : Fin 3, Complex.exp (-(Real.pi : ℂ) * Complex.I * (k j : ℂ) *
          ((octSign (σ j) * (x j + L / 2) : ℝ) : ℂ) / (L : ℂ)))) =
      fun x => ((8 : ℂ) * Complex.I) *
        ((f x * ∏ j : Fin 3, Real.sin (Real.pi * (k j : ℝ) * (x j + L / 2) / L)) : ℂ) :=
    funext fun x => by
      rw [← Finset.mul_sum, sum_octant_exp_eq_sine k x]
      simp only [Complex.ofReal_prod]
      ring
  rw [hsum_fn, integral_const_mul, setIntegral_congr_set (openBox3_ae_eq_boxSetND hL)]
  rw [Complex.real_smul]
  have hL_ne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  push_cast
  field_simp [hL_ne]
  ring

/-- Bijection between nonzero integer triples `{k : Fin 3 → ℤ | ∀ j, k j ≠ 0}` and
`(Fin 3 → ℕ) × (Fin 3 → Bool)` via `k j = (if σ j then 1 else -1) * (n j + 1)`. -/
private def nonzeroInt3Equiv :
    {k : Fin 3 → ℤ // ∀ j : Fin 3, k j ≠ 0} ≃ (Fin 3 → ℕ) × (Fin 3 → Bool) where
  toFun k := (fun j => (k.1 j).natAbs - 1, fun j => decide (0 < k.1 j))
  invFun p :=
    ⟨fun j => (if p.2 j then (1 : ℤ) else -1) * ((p.1 j : ℤ) + 1), fun j => by
      have hpos : (0 : ℤ) < (p.1 j : ℤ) + 1 := by positivity
      cases p.2 j <;> simp <;> omega⟩
  left_inv k := by
    ext j
    have hne := k.2 j
    by_cases hpos : 0 < k.1 j
    · simp only [hpos, decide_true, ↓reduceIte, one_mul]
      have hna : (k.1 j).natAbs ≥ 1 := by omega
      omega
    · simp only [hpos, decide_false, Bool.false_eq_true, ↓reduceIte, neg_one_mul]
      have hna : (k.1 j).natAbs ≥ 1 := by omega
      omega
  right_inv p := by
    ext j
    · simp only
      cases p.2 j <;> simp <;> omega
    · simp only
      have hpos : (0 : ℤ) < (p.1 j : ℤ) + 1 := by positivity
      rcases Bool.eq_false_or_eq_true (p.2 j) with hb | hb <;>
        simp only [hb, Bool.false_eq_true, ↓reduceIte, neg_one_mul, one_mul,
          decide_eq_false_iff_not, decide_eq_true_eq, not_lt] <;> omega

/-- **3D Dirichlet Sine Parseval Identity on `Q_L`:**
For any continuous functions `f, g : R3 → ℝ`,
`∑'_{n : Fin 3 → ℕ} dirSineCoeff L f n * dirSineCoeff L g n = ∫ x in boxSetND b3 L, f x * g x`. -/
theorem dirSine3D_parseval {L : ℝ} (hL : 0 < L) {f g : R3 → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    HasSum (fun n : Fin 3 → ℕ => dirSineCoeff L f n * dirSineCoeff L g n)
      (∫ x in boxSetND b3 L, f x * g x) := by
  have hpars :=
    UnitAddTorus.hasSum_prod_mFourierCoeff (oddExtTorusLp hL f hf) (oddExtTorusLp hL g hg)
  -- Step 1: Evaluate the RHS inner product on `UnitAddTorus (Fin 3)` as `(L³)⁻¹ * ∫_{Q_L} f g`:
  have hrhs : ∫ τ, starRingEnd ℂ (oddExtTorusLp hL f hf τ) *
    oddExtTorusLp hL g hg τ ∂torusMeasure3 =
      ((L ^ 3)⁻¹ * ∫ x in boxSetND b3 L, f x * g x : ℝ) := by
    have hcongr : ∫ τ, starRingEnd ℂ (oddExtTorusLp hL f hf τ) *
      oddExtTorusLp hL g hg τ ∂torusMeasure3 =
        ∫ τ, starRingEnd ℂ (oddExt3D L f (torusToBox b3 (2 * L) τ)) *
          oddExt3D L g (torusToBox b3 (2 * L) τ) ∂torusMeasure3 := by
      refine integral_congr_ae ?_
      filter_upwards [(oddExt_memLp hL f hf).coeFn_toLp, (oddExt_memLp hL g hg).coeFn_toLp]
        with τ h1 h2
      rw [oddExtTorusLp, oddExtTorusLp, h1, h2]
    rw [hcongr]
    let H : R3 → ℂ := fun y => starRingEnd ℂ (oddExt3D L f y) * oddExt3D L g y
    have hH_val : ∀ y : R3, H y = ((f (WithLp.toLp 2 (fun j : Fin 3 => |y j| - L / 2)) *
        g (WithLp.toLp 2 (fun j : Fin 3 => |y j| - L / 2)) : ℝ) : ℂ) := fun y => by
      dsimp only [H, oddExt3D]
      rw [RingHom.map_mul, Complex.conj_ofReal, Complex.conj_ofReal, ← Complex.ofReal_mul,
        ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      congr 1
      have hs : (∏ j : Fin 3, if 0 < y j then (1 : ℝ) else -1) *
          (∏ j : Fin 3, if 0 < y j then (1 : ℝ) else -1) = 1 := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one fun j _ => by split_ifs <;> norm_num
      calc (∏ j : Fin 3, if 0 < y j then (1 : ℝ) else -1) *
              f (WithLp.toLp 2 (fun j : Fin 3 => |y j| - L / 2)) *
            ((∏ j : Fin 3, if 0 < y j then (1 : ℝ) else -1) *
              g (WithLp.toLp 2 (fun j : Fin 3 => |y j| - L / 2)))
          = ((∏ j : Fin 3, if 0 < y j then (1 : ℝ) else -1) *
              (∏ j : Fin 3, if 0 < y j then (1 : ℝ) else -1)) *
            (f (WithLp.toLp 2 (fun j : Fin 3 => |y j| - L / 2)) *
              g (WithLp.toLp 2 (fun j : Fin 3 => |y j| - L / 2))) := by ring
        _ = _ := by rw [hs, one_mul]
    have hH_cont : Continuous H := by
      have hfold : Continuous (fun y : R3 => WithLp.toLp 2 (fun j : Fin 3 => |y j| - L / 2)) :=
        (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
          (continuous_pi fun j =>
            ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.abs).sub continuous_const)
      have hEq : H = fun y => ((f (WithLp.toLp 2 (fun j : Fin 3 => |y j| - L / 2)) *
          g (WithLp.toLp 2 (fun j : Fin 3 => |y j| - L / 2)) : ℝ) : ℂ) := funext hH_val
      rw [hEq]
      exact Complex.continuous_ofReal.comp ((hf.comp hfold).mul (hg.comp hfold))
    rw [integral_torusToBox b3 (by positivity : 0 < 2 * L) hH_cont.aestronglyMeasurable]
    rw [← setIntegral_congr_set (iUnion_openOctant3_ae_eq_box2L hL)]
    have hdisj : Pairwise (Function.onFun Disjoint (openOctant3 L)) := by
      intro σ₁ σ₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro y h1 h2
      have hex : ∃ j : Fin 3, σ₁ j ≠ σ₂ j := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      obtain ⟨j, hj⟩ := hex
      have hy1 := h1 j; have hy2 := h2 j
      cases hσ1 : σ₁ j <;> cases hσ2 : σ₂ j <;>
        simp only [hσ1, hσ2, Bool.false_eq_true, ↓reduceIte] at hy1 hy2 hj
      · exact absurd rfl hj
      · linarith [hy1.2, hy2.1]
      · linarith [hy1.1, hy2.2]
      · exact absurd rfl hj
    have hH_int : ∀ σ : Fin 3 → Bool, IntegrableOn H (openOctant3 L σ) volume := fun σ =>
      (integrableOn_boxSetND_of_continuousC b3 (2 * L) hH_cont).mono_set (fun y hy j => by
        rw [sl_inner_b3 j]
        have h := hy j
        cases hbj : σ j <;> simp only [hbj, ↓reduceIte, Bool.false_eq_true] at h <;>
          exact ⟨by linarith [h.1], by linarith [h.2]⟩)
    rw [setIntegral_iUnion_fintype_aux (fun σ => measurableSet_openOctant3 L σ) hdisj hH_int]
    have hoct : ∀ σ : Fin 3 → Bool, ∫ y in openOctant3 L σ, H y =
        ((∫ x in boxSetND b3 L, f x * g x : ℝ) : ℂ) := fun σ => by
      have hmp := octantMap_measurePreserving L σ
      let eσ : R3 ≃ᵐ R3 :=
        { toFun := octantMap L σ, invFun := octantMapInv L σ
          left_inv := octantMap_left_inv L σ, right_inv := octantMap_right_inv L σ
          measurable_toFun := hmp.measurable
          measurable_invFun := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurable.comp
            (measurable_pi_iff.mpr fun j =>
              (measurable_const.mul (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable).sub
                measurable_const) }
      have hpre : octantMap L σ ⁻¹' openOctant3 L σ = openBox3 L := by
        ext x
        simp only [Set.mem_preimage, openOctant3, openBox3, Set.mem_ofPred_eq, octantMap]
        refine forall_congr' fun j => ?_
        cases σ j <;> simp only [octSign, Bool.false_eq_true, ↓reduceIte,
          Set.mem_Ioo, one_mul, neg_one_mul]
        · constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
        · constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
      have hchg := hmp.setIntegral_preimage_emb eσ.measurableEmbedding H (openOctant3 L σ)
      rw [hpre] at hchg
      rw [← hchg]
      have hcongr2 : ∫ x in openBox3 L, H (octantMap L σ x) =
          ∫ x in openBox3 L, ((f x * g x : ℝ) : ℂ) := by
        refine setIntegral_congr_fun (measurableSet_openBox3 L) fun x hx => ?_
        rw [hH_val]
        have habs : WithLp.toLp 2 (fun j : Fin 3 => |(octantMap L σ x) j| - L / 2) = x := by
          ext j; simp only [octantMap, WithLp.ofLp_toLp, abs_mul]
          have h1 : |octSign (σ j)| = 1 := by cases σ j <;> simp [octSign]
          rw [h1, one_mul, abs_of_pos (by linarith [(hx j).1])]; ring
        rw [habs]
      rw [hcongr2, setIntegral_congr_set (openBox3_ae_eq_boxSetND hL)]
      exact integral_ofReal
    simp_rw [hoct, Finset.sum_const, Finset.card_univ]
    have hcard : Fintype.card (Fin 3 → Bool) = 8 := by decide
    rw [hcard, nsmul_eq_mul, Complex.real_smul]
    push_cast
    have hL_ne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
    field_simp [hL_ne]; ring
  change HasSum _ (∫ τ, starRingEnd ℂ (oddExtTorusLp hL f hf τ) *
    oddExtTorusLp hL g hg τ ∂torusMeasure3) at hpars
  rw [hrhs] at hpars
  -- Step 2: Evaluate each Fourier term `conj (c_k(f)) * c_k(g)`:
  have hzero : ∀ k : Fin 3 → ℤ, (∃ j : Fin 3, k j = 0) →
      starRingEnd ℂ (UnitAddTorus.mFourierCoeff (oddExtTorusLp hL f hf) k) *
        UnitAddTorus.mFourierCoeff (oddExtTorusLp hL g hg) k = 0 := by
    intro k ⟨j, hj⟩
    rw [mFourierCoeff_oddExtTorusLp hL f hf k]
    have hprod0 : ∀ x : R3, ∏ i : Fin 3, Real.sin (Real.pi * (k i : ℝ) * (x i + L / 2) / L) = 0 :=
      fun x => Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
    simp [hprod0]
  have hnz_val : ∀ (n : Fin 3 → ℕ) (σ : Fin 3 → Bool),
      let k := (nonzeroInt3Equiv.symm (n, σ)).1
      starRingEnd ℂ (UnitAddTorus.mFourierCoeff (oddExtTorusLp hL f hf) k) *
        UnitAddTorus.mFourierCoeff (oddExtTorusLp hL g hg) k =
        (((8 * L ^ 3)⁻¹ * (dirSineCoeff L f n * dirSineCoeff L g n) : ℝ) : ℂ) := by
    intro n σ k
    have hcoeff : ∀ (h : R3 → ℝ) (hh : Continuous h),
        UnitAddTorus.mFourierCoeff (oddExtTorusLp hL h hh) k =
          Complex.I * (((L ^ 3)⁻¹ * (Real.sqrt (L / 2) ^ 3) * (∏ j : Fin 3, octSign (σ j)) *
            dirSineCoeff L h n : ℝ) : ℂ) := by
      intro h hh
      rw [mFourierCoeff_oddExtTorusLp hL h hh k]
      have hsin_eq : ∀ x : R3,
          ∏ j : Fin 3, Real.sin (Real.pi * (k j : ℝ) * (x j + L / 2) / L) =
            Real.sqrt (L / 2) ^ 3 * (∏ j : Fin 3, octSign (σ j)) * dirSine3D L n x := fun x => by
        have h1 : ∀ j : Fin 3, Real.sin (Real.pi * (k j : ℝ) * (x j + L / 2) / L) =
            Real.sqrt (L / 2) * octSign (σ j) * dirSine1D L (n j) (x j) := fun j => by
          have hkj : (k j : ℝ) = octSign (σ j) * ((n j : ℝ) + 1) := by
            cases hbj : σ j <;> simp [k, nonzeroInt3Equiv, octSign, hbj]
          rw [hkj]
          unfold dirSine1D
          have hsq : Real.sqrt (L / 2) * Real.sqrt (2 / L) = 1 := by
            rw [← Real.sqrt_mul (by positivity)]
            have h1' : L / 2 * (2 / L) = 1 := by field_simp [hL.ne']
            rw [h1', Real.sqrt_one]
          cases σ j
          · simp only [octSign, Bool.false_eq_true, ↓reduceIte, neg_one_mul]
            have harg : Real.pi * -((n j : ℝ) + 1) * (x j + L / 2) / L =
                -(Real.pi * ((n j : ℝ) + 1) * (x j + L / 2) / L) := by ring
            rw [harg, Real.sin_neg]
            calc -Real.sin (Real.pi * ((n j : ℝ) + 1) * (x j + L / 2) / L)
                = -(Real.sqrt (L / 2) * Real.sqrt (2 / L)) *
                    Real.sin (Real.pi * ((n j : ℝ) + 1) * (x j + L / 2) / L) := by
                    rw [hsq]; ring
              _ = _ := by ring
          · simp only [octSign, ↓reduceIte, one_mul]
            calc Real.sin (Real.pi * ((n j : ℝ) + 1) * (x j + L / 2) / L)
                = (Real.sqrt (L / 2) * Real.sqrt (2 / L)) *
                    Real.sin (Real.pi * ((n j : ℝ) + 1) * (x j + L / 2) / L) := by
                    rw [hsq, one_mul]
              _ = _ := by ring
        rw [Fin.prod_univ_three, Fin.prod_univ_three, h1 0, h1 1, h1 2]
        unfold dirSine3D; ring
      have hint_eq : ∫ x in boxSetND b3 L,
          ((h x * ∏ j : Fin 3, Real.sin (Real.pi * (k j : ℝ) * (x j + L / 2) / L)) : ℂ) =
          (((Real.sqrt (L / 2) ^ 3 * (∏ j : Fin 3, octSign (σ j)) *
            dirSineCoeff L h n : ℝ) : ℂ)) := by
        have hfn : (fun x : R3 =>
            ((h x * ∏ j : Fin 3, Real.sin (Real.pi * (k j : ℝ) * (x j + L / 2) / L)) : ℂ)) =
            fun x => Complex.ofReal ((Real.sqrt (L / 2) ^ 3 * (∏ j : Fin 3, octSign (σ j))) *
              (h x * dirSine3D L n x)) := funext fun x => by
          rw [← Complex.ofReal_mul, hsin_eq x]
          congr 1; ring
        rw [hfn]
        have hio : ∫ x in boxSetND b3 L,
            Complex.ofReal ((Real.sqrt (L / 2) ^ 3 * (∏ j : Fin 3, octSign (σ j))) *
              (h x * dirSine3D L n x)) =
            Complex.ofReal (∫ x in boxSetND b3 L,
              (Real.sqrt (L / 2) ^ 3 * (∏ j : Fin 3, octSign (σ j))) *
                (h x * dirSine3D L n x)) := integral_ofReal
        rw [hio, integral_const_mul]
        rfl
      rw [hint_eq]
      push_cast; ring
    rw [hcoeff f hf, hcoeff g hg, map_mul, Complex.conj_I, Complex.conj_ofReal]
    have hI2 : (-Complex.I) * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
    have hsq_sign : (∏ j : Fin 3, octSign (σ j)) ^ 2 = 1 := by
      rw [← Finset.prod_pow]; exact Finset.prod_eq_one fun j _ => octSign_sq (σ j)
    have hsq_rt : (Real.sqrt (L / 2) ^ 3) ^ 2 = (L / 2) ^ 3 := by
      rw [← pow_mul, mul_comm 3 2, pow_mul, Real.sq_sqrt (by positivity)]
    have hprod_real : ((L ^ 3)⁻¹ * Real.sqrt (L / 2) ^ 3 * (∏ j : Fin 3, octSign (σ j)) *
        dirSineCoeff L f n) *
        ((L ^ 3)⁻¹ * Real.sqrt (L / 2) ^ 3 * (∏ j : Fin 3, octSign (σ j)) *
        dirSineCoeff L g n) =
        (8 * L ^ 3)⁻¹ * (dirSineCoeff L f n * dirSineCoeff L g n) := by
      have h1 : ((L ^ 3)⁻¹ * Real.sqrt (L / 2) ^ 3 * (∏ j : Fin 3, octSign (σ j)) *
          dirSineCoeff L f n) *
          ((L ^ 3)⁻¹ * Real.sqrt (L / 2) ^ 3 * (∏ j : Fin 3, octSign (σ j)) *
          dirSineCoeff L g n) =
          (L ^ 3)⁻¹ ^ 2 * (Real.sqrt (L / 2) ^ 3) ^ 2 * (∏ j : Fin 3, octSign (σ j)) ^ 2 *
          (dirSineCoeff L f n * dirSineCoeff L g n) := by ring
      rw [h1, hsq_rt, hsq_sign, mul_one]
      field_simp [hL.ne']; ring
    calc (-Complex.I) *
          (((L ^ 3)⁻¹ * Real.sqrt (L / 2) ^ 3 * (∏ j : Fin 3, octSign (σ j)) *
            dirSineCoeff L f n : ℝ) : ℂ) *
        (Complex.I *
          (((L ^ 3)⁻¹ * Real.sqrt (L / 2) ^ 3 * (∏ j : Fin 3, octSign (σ j)) *
            dirSineCoeff L g n : ℝ) : ℂ))
        = ((-Complex.I) * Complex.I) *
          ((((L ^ 3)⁻¹ * Real.sqrt (L / 2) ^ 3 * (∏ j : Fin 3, octSign (σ j)) *
            dirSineCoeff L f n) *
            ((L ^ 3)⁻¹ * Real.sqrt (L / 2) ^ 3 * (∏ j : Fin 3, octSign (σ j)) *
            dirSineCoeff L g n) : ℝ) : ℂ) := by push_cast; ring
      _ = _ := by rw [hI2, one_mul, hprod_real]
  -- Step 3: Restrict `hpars` to `{k // ∀ j, k j ≠ 0}`, reindex via `nonzeroInt3Equiv`, sum over
  -- `σ`:
  have hsub_sum : HasSum
      (fun k : {k : Fin 3 → ℤ // ∀ j : Fin 3, k j ≠ 0} =>
        starRingEnd ℂ (UnitAddTorus.mFourierCoeff (oddExtTorusLp hL f hf) k.1) *
          UnitAddTorus.mFourierCoeff (oddExtTorusLp hL g hg) k.1)
      (Complex.ofReal ((L ^ 3)⁻¹ * ∫ x in boxSetND b3 L, f x * g x)) := by
    have hsub := (hasSum_subtype_iff_of_support_subset (s := {k : Fin 3 → ℤ | ∀ j, k j ≠ 0})
      (fun k hk => by
        by_contra hnot
        simp only [Set.mem_ofPred_eq, not_forall, not_not] at hnot
        exact hk (hzero k hnot))).mpr hpars
    exact hsub
  have hprod_sum : HasSum
      (fun p : (Fin 3 → ℕ) × (Fin 3 → Bool) =>
        Complex.ofReal ((8 * L ^ 3)⁻¹ * (dirSineCoeff L f p.1 * dirSineCoeff L g p.1)))
      (Complex.ofReal ((L ^ 3)⁻¹ * ∫ x in boxSetND b3 L, f x * g x)) := by
    have h1 := (nonzeroInt3Equiv.symm.hasSum_iff).mpr hsub_sum
    exact h1.congr_fun fun ⟨n, σ⟩ => (hnz_val n σ).symm
  -- Take real part, sum over the 8-element finite type `σ : Fin 3 → Bool`, and multiply by `L³`:
  have hreal : HasSum
      (fun p : (Fin 3 → ℕ) × (Fin 3 → Bool) =>
        (8 * L ^ 3)⁻¹ * (dirSineCoeff L f p.1 * dirSineCoeff L g p.1))
      ((L ^ 3)⁻¹ * ∫ x in boxSetND b3 L, f x * g x) := by
    have hre := Complex.reCLM.hasSum hprod_sum
    exact (hre.congr_fun fun p => by
      simp only [Complex.reCLM_apply, Complex.ofReal_re]).trans_eq
      (by simp only [Complex.reCLM_apply, Complex.ofReal_re])
  have hsum_n : HasSum
      (fun n : Fin 3 → ℕ =>
        ∑ σ : Fin 3 → Bool, (8 * L ^ 3)⁻¹ * (dirSineCoeff L f n * dirSineCoeff L g n))
      ((L ^ 3)⁻¹ * ∫ x in boxSetND b3 L, f x * g x) :=
    hreal.prod_fiberwise fun n => hasSum_fintype _
  have hcard8 : ∀ n : Fin 3 → ℕ,
      (∑ _σ : Fin 3 → Bool, (8 * L ^ 3)⁻¹ * (dirSineCoeff L f n * dirSineCoeff L g n)) =
        (L ^ 3)⁻¹ * (dirSineCoeff L f n * dirSineCoeff L g n) := fun n => by
    rw [Finset.sum_const, Finset.card_univ]
    have hc : Fintype.card (Fin 3 → Bool) = 8 := by decide
    rw [hc, nsmul_eq_mul]; field_simp [hL.ne']; ring
  have hscaled := (hsum_n.congr_fun fun n => (hcard8 n).symm).mul_left (L ^ 3)
  have hL3 : L ^ 3 ≠ 0 := pow_ne_zero 3 hL.ne'
  refine (hscaled.congr_fun fun n => ?_).trans_eq ?_
  · field_simp [hL3]
  · field_simp [hL3]

theorem dirSine3D_bessel {L : ℝ} (hL : 0 < L) {f : R3 → ℝ} (hf : Continuous f) :
    HasSum (fun n : Fin 3 → ℕ => dirSineCoeff L f n ^ 2)
      (∫ x in boxSetND b3 L, f x ^ 2) := by
  simpa [sq] using dirSine3D_parseval hL hf hf

/-- Explicit `L² → L^∞` constant for the 3D Dirichlet Green's operator `G₀` on `Q_L`. -/
def dirGreenLinfConst (L : ℝ) : ℝ :=
  Real.sqrt (2 / L) ^ 3 * Real.sqrt (∑' n : Fin 3 → ℕ, (dirEig3D L n)⁻¹ ^ 2)

lemma dirGreenLinfConst_nonneg (L : ℝ) : 0 ≤ dirGreenLinfConst L := by
  unfold dirGreenLinfConst; positivity

/-- **Exact 3D Dirichlet Green's Operator (`C(closedBox3 L)` realization):**
`(G₀ f)(x) = ∑'_{n : Fin 3 → ℕ} (dirSineCoeff L f n / dirEig3D L n) * dirSine3D L n x`. -/
def dirichletGreenC (L : ℝ) (f : R3 → ℝ) (x : R3) : ℝ :=
  ∑' n : Fin 3 → ℕ, (dirSineCoeff L f n / dirEig3D L n) * dirSine3D L n x

/-- Summability of the uniform-norm majorant `|c_n(f)| / λ_n` for any continuous `f : R3 → ℝ`. -/
lemma summable_abs_dirSineCoeff_div_eig {L : ℝ} (hL : 0 < L) {f : R3 → ℝ} (hf : Continuous f) :
    Summable (fun n : Fin 3 → ℕ => |dirSineCoeff L f n / dirEig3D L n|) := by
  have h1 : Summable (fun n : Fin 3 → ℕ => dirSineCoeff L f n ^ 2) :=
    (dirSine3D_bessel hL hf).summable
  have h2 : Summable (fun n : Fin 3 → ℕ => (dirEig3D L n)⁻¹ ^ 2) :=
    summable_inv_dirEig3D_sq hL
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_)
    ((h1.add h2).mul_left (1 / 2 : ℝ))
  have hpos := dirEig3D_pos hL n
  rw [div_eq_mul_inv, abs_mul, abs_of_pos (inv_pos.mpr hpos)]
  have hsq : 0 ≤ (|dirSineCoeff L f n| - (dirEig3D L n)⁻¹) ^ 2 := sq_nonneg _
  nlinarith [sq_abs (dirSineCoeff L f n), hsq]

/-- Continuity of `dirichletGreenC L f` on all of `R3` (Weierstrass M-test!). -/
theorem continuous_dirichletGreenC {L : ℝ} (hL : 0 < L) {f : R3 → ℝ} (hf : Continuous f) :
    Continuous (dirichletGreenC L f) := by
  unfold dirichletGreenC
  refine continuous_tsum
    (fun n => continuous_const.mul (dirSine3D_contDiff L n).continuous)
    ((summable_abs_dirSineCoeff_div_eig hL hf).mul_right (Real.sqrt (2 / L) ^ 3))
    (fun n x => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_dirSine3D_le hL n x) (abs_nonneg _)

/-- Exact zero Dirichlet boundary condition `VanishesBoxBdryR L (dirichletGreenC L f)`. -/
theorem dirichletGreenC_vanishesBoxBdry {L : ℝ} (hL : 0 < L) (f : R3 → ℝ) :
    VanishesBoxBdryR L (dirichletGreenC L f) := by
  intro j y hy
  constructor <;>
    · unfold dirichletGreenC
      have h0 : ∀ n : Fin 3 → ℕ,
          (dirSineCoeff L f n / dirEig3D L n) *
            dirSine3D L n (boxPoint b3 j (L / 2) y) = 0 := fun n => by
        rw [(dirSine3D_vanishesBoxBdry hL n j y hy).1, mul_zero]
      have h0' : ∀ n : Fin 3 → ℕ,
          (dirSineCoeff L f n / dirEig3D L n) *
            dirSine3D L n (boxPoint b3 j (-L / 2) y) = 0 := fun n => by
        rw [(dirSine3D_vanishesBoxBdry hL n j y hy).2, mul_zero]
      simp [h0, h0']

/-- **Exact `L²(Q_L) → L^∞(R3)` Bound for the 3D Dirichlet Green's Operator `G₀`:**
`|dirichletGreenC L f x| ≤ dirGreenLinfConst L * √(∫_{Q_L} f²)`. -/
theorem abs_dirichletGreenC_le {L : ℝ} (hL : 0 < L) {f : R3 → ℝ} (hf : Continuous f) (x : R3) :
    |dirichletGreenC L f x| ≤
      dirGreenLinfConst L * Real.sqrt (∫ y in boxSetND b3 L, f y ^ 2) := by
  unfold dirichletGreenC dirGreenLinfConst
  have hsum_maj := (summable_abs_dirSineCoeff_div_eig hL hf).mul_right (Real.sqrt (2 / L) ^ 3)
  have habs_le : |∑' n : Fin 3 → ℕ, (dirSineCoeff L f n / dirEig3D L n) * dirSine3D L n x| ≤
      Real.sqrt (2 / L) ^ 3 * ∑' n : Fin 3 → ℕ, |dirSineCoeff L f n / dirEig3D L n| := by
    have hbd_n : ∀ n : Fin 3 → ℕ,
        |(dirSineCoeff L f n / dirEig3D L n) * dirSine3D L n x| ≤
          |dirSineCoeff L f n / dirEig3D L n| * Real.sqrt (2 / L) ^ 3 := fun n => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_dirSine3D_le hL n x) (abs_nonneg _)
    have h1 : |∑' n : Fin 3 → ℕ, (dirSineCoeff L f n / dirEig3D L n) * dirSine3D L n x| ≤
        ∑' n : Fin 3 → ℕ, |(dirSineCoeff L f n / dirEig3D L n) * dirSine3D L n x| := by
      have h := norm_tsum_le_tsum_norm
        (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
          (fun n => by rw [Real.norm_eq_abs]; exact hbd_n n) hsum_maj)
      simp only [Real.norm_eq_abs] at h
      exact h
    have h2 : ∑' n : Fin 3 → ℕ, |(dirSineCoeff L f n / dirEig3D L n) * dirSine3D L n x| ≤
        ∑' n : Fin 3 → ℕ, |dirSineCoeff L f n / dirEig3D L n| * Real.sqrt (2 / L) ^ 3 :=
      Summable.tsum_le_tsum hbd_n
        (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hbd_n hsum_maj) hsum_maj
    rw [tsum_mul_right, mul_comm _ (Real.sqrt (2 / L) ^ 3)] at h2
    exact h1.trans h2
  -- Discrete Cauchy-Schwarz on `∑' n, |c_n| * λ_n⁻¹`:
  have hcs : ∑' n : Fin 3 → ℕ, |dirSineCoeff L f n / dirEig3D L n| ≤
      Real.sqrt (∑' n : Fin 3 → ℕ, (dirEig3D L n)⁻¹ ^ 2) *
        Real.sqrt (∫ y in boxSetND b3 L, f y ^ 2) := by
    set A := ∑' n : Fin 3 → ℕ, (dirEig3D L n)⁻¹ ^ 2
    set B := ∫ y in boxSetND b3 L, f y ^ 2
    have hA_nn : 0 ≤ A := tsum_nonneg fun _ => sq_nonneg _
    have hB_nn : 0 ≤ B := setIntegral_nonneg (measurableSet_boxSetND b3 L) fun _ _ => sq_nonneg _
    have hB_eq : ∑' n : Fin 3 → ℕ, dirSineCoeff L f n ^ 2 = B := (dirSine3D_bessel hL hf).tsum_eq
    have hsum_A : Summable (fun n : Fin 3 → ℕ => (dirEig3D L n)⁻¹ ^ 2) :=
      summable_inv_dirEig3D_sq hL
    have hsum_B : Summable (fun n : Fin 3 → ℕ => dirSineCoeff L f n ^ 2) :=
      (dirSine3D_bessel hL hf).summable
    have hterm_eq : ∀ n : Fin 3 → ℕ,
        |dirSineCoeff L f n / dirEig3D L n| = |dirSineCoeff L f n| * (dirEig3D L n)⁻¹ := fun n => by
      rw [div_eq_mul_inv, abs_mul, abs_of_pos (inv_pos.mpr (dirEig3D_pos hL n))]
    simp_rw [hterm_eq]
    by_cases hB0 : B = 0
    · have hc0 : ∀ n : Fin 3 → ℕ, dirSineCoeff L f n = 0 := fun n => by
        have hle := hsum_B.le_tsum n (fun _ _ => sq_nonneg _)
        rw [hB_eq, hB0] at hle
        exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
      simp [hc0, hB0]
    · have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
      have hA_pos : 0 < A := by
        have h0 := hsum_A.le_tsum (fun _ => 0) (fun _ _ => sq_nonneg _)
        have hp : 0 < (dirEig3D L (fun _ => 0))⁻¹ ^ 2 := by
          have := dirEig3D_pos hL (fun _ => 0); positivity
        linarith
      set t : ℝ := Real.sqrt (A / B)
      have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hA_pos hB_pos)
      have hpw : ∀ n : Fin 3 → ℕ, |dirSineCoeff L f n| * (dirEig3D L n)⁻¹ ≤
          (t / 2) * dirSineCoeff L f n ^ 2 + (1 / (2 * t)) * (dirEig3D L n)⁻¹ ^ 2 := fun n => by
        have hsq : 0 ≤ (t * |dirSineCoeff L f n| - (dirEig3D L n)⁻¹) ^ 2 / (2 * t) := by positivity
        have hexp : (t * |dirSineCoeff L f n| - (dirEig3D L n)⁻¹) ^ 2 / (2 * t) =
            (t / 2) * dirSineCoeff L f n ^ 2 + (1 / (2 * t)) * (dirEig3D L n)⁻¹ ^ 2 -
              |dirSineCoeff L f n| * (dirEig3D L n)⁻¹ := by
          rw [sub_sq, mul_pow, sq_abs]; field_simp [ht_pos.ne']; ring
        linarith
      have hle := Summable.tsum_le_tsum hpw
        ((summable_abs_dirSineCoeff_div_eig hL hf).congr hterm_eq)
        ((hsum_B.mul_left (t / 2)).add (hsum_A.mul_left (1 / (2 * t))))
      rw [Summable.tsum_add (hsum_B.mul_left _) (hsum_A.mul_left _),
        tsum_mul_left, tsum_mul_left, hB_eq] at hle
      have hval : (t / 2) * B + (1 / (2 * t)) * A = Real.sqrt A * Real.sqrt B := by
        have ht_sq : t ^ 2 = A / B := Real.sq_sqrt (div_nonneg hA_nn hB_nn)
        have h1 : (t / 2) * B + (1 / (2 * t)) * A = (t ^ 2 * B + A) / (2 * t) := by
          field_simp [ht_pos.ne']
        rw [h1, ht_sq, div_mul_cancel₀ _ hB_pos.ne']
        have h2 : (A + A) / (2 * t) = A / t := by field_simp [ht_pos.ne']; ring
        rw [h2]
        dsimp only [t]
        rw [Real.sqrt_div hA_nn]
        have hsqA : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt hA_nn
        have hrtA : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA_pos).ne'
        rw [div_div_eq_mul_div, div_eq_iff hrtA]
        linear_combination Real.sqrt B * hsqA.symm
      linarith
  calc |∑' n : Fin 3 → ℕ, (dirSineCoeff L f n / dirEig3D L n) * dirSine3D L n x|
      ≤ Real.sqrt (2 / L) ^ 3 * ∑' n : Fin 3 → ℕ, |dirSineCoeff L f n / dirEig3D L n| := habs_le
    _ ≤ Real.sqrt (2 / L) ^ 3 *
          (Real.sqrt (∑' n : Fin 3 → ℕ, (dirEig3D L n)⁻¹ ^ 2) *
            Real.sqrt (∫ y in boxSetND b3 L, f y ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = _ := by ring

/-- Linearity of `dirichletGreenC L`: `G₀ (f + g) = G₀ f + G₀ g` and `G₀ (c • f) = c • G₀ f`. -/
lemma dirichletGreenC_add {L : ℝ} (hL : 0 < L) {f g : R3 → ℝ}
    (hf : Continuous f) (hg : Continuous g) (x : R3) :
    dirichletGreenC L (fun y => f y + g y) x = dirichletGreenC L f x + dirichletGreenC L g x := by
  unfold dirichletGreenC
  have hsum : ∀ (h : R3 → ℝ), Continuous h →
      Summable (fun n : Fin 3 → ℕ => (dirSineCoeff L h n / dirEig3D L n) * dirSine3D L n x) :=
    fun h hh => Summable.of_norm_bounded
      ((summable_abs_dirSineCoeff_div_eig hL hh).mul_right (Real.sqrt (2 / L) ^ 3))
      (fun n => by rw [Real.norm_eq_abs, abs_mul]
                   exact mul_le_mul_of_nonneg_left (abs_dirSine3D_le hL n x) (abs_nonneg _))
  have hc_add : ∀ n : Fin 3 → ℕ,
      dirSineCoeff L (fun y => f y + g y) n = dirSineCoeff L f n + dirSineCoeff L g n := fun n => by
    unfold dirSineCoeff
    have hfn : (fun y : R3 => (f y + g y) * dirSine3D L n y) =
        fun y => f y * dirSine3D L n y + g y * dirSine3D L n y := funext fun y => add_mul _ _ _
    rw [hfn, integral_add
      (integrableOn_boxSetND_of_continuousR b3 L (f := fun y => f y * dirSine3D L n y)
        (hf.mul (dirSine3D_contDiff L n).continuous))
      (integrableOn_boxSetND_of_continuousR b3 L (f := fun y => g y * dirSine3D L n y)
        (hg.mul (dirSine3D_contDiff L n).continuous))]
  have hterm : (fun n : Fin 3 → ℕ =>
      (dirSineCoeff L (fun y => f y + g y) n / dirEig3D L n) * dirSine3D L n x) =
      fun n => (dirSineCoeff L f n / dirEig3D L n) * dirSine3D L n x +
        (dirSineCoeff L g n / dirEig3D L n) * dirSine3D L n x := funext fun n => by
    rw [hc_add n]; ring
  rw [hterm, Summable.tsum_add (hsum f hf) (hsum g hg)]

lemma dirichletGreenC_sub {L : ℝ} (hL : 0 < L) {f g : R3 → ℝ}
    (hf : Continuous f) (hg : Continuous g) (x : R3) :
    dirichletGreenC L (fun y => f y - g y) x = dirichletGreenC L f x - dirichletGreenC L g x := by
  have hneg : ∀ y, f y - g y = f y + (-g y) := fun y => sub_eq_add_neg _ _
  have hneg_g : dirichletGreenC L (fun y => -g y) x = -dirichletGreenC L g x := by
    unfold dirichletGreenC
    have hc : ∀ n : Fin 3 → ℕ, dirSineCoeff L (fun y => -g y) n = -dirSineCoeff L g n := fun n => by
      unfold dirSineCoeff
      simp_rw [neg_mul]; exact integral_neg _
    simp_rw [hc, neg_div, neg_mul, tsum_neg]
  simp_rw [hneg]
  have hgn : Continuous (fun y => -g y) := hg.neg
  rw [dirichletGreenC_add hL hf hgn x, hneg_g, sub_eq_add_neg]

lemma dirichletGreenC_smul {L : ℝ} (_hL : 0 < L) (c : ℝ) (f : R3 → ℝ) (x : R3) :
    dirichletGreenC L (fun y => c * f y) x = c * dirichletGreenC L f x := by
  unfold dirichletGreenC
  have hc : ∀ n : Fin 3 → ℕ, dirSineCoeff L (fun y => c * f y) n = c * dirSineCoeff L f n :=
    fun n => by
    unfold dirSineCoeff
    simp_rw [mul_assoc]; exact integral_const_mul c _
  have hfn : (fun n : Fin 3 → ℕ => (dirSineCoeff L (fun y => c * f y) n / dirEig3D L n) *
      dirSine3D L n x) =
      fun n => c * ((dirSineCoeff L f n / dirEig3D L n) * dirSine3D L n x) := funext fun n => by
    rw [hc n]; ring
  rw [hfn, tsum_mul_left]

/-- Helper: Pythagoras for finite sums of pairwise orthogonal vectors in any real inner product
space. -/
private lemma norm_finset_sum_sq_of_orth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} (v : ι → E) (horth : ∀ i j, i ≠ j → ⟪v i, v j⟫_ℝ = 0)
    (s : Finset ι) :
    ‖∑ i ∈ s, v i‖ ^ 2 = ∑ i ∈ s, ‖v i‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, norm_add_sq_real, ih]
    have hinner : ⟪v a, ∑ i ∈ s, v i⟫_ℝ = 0 := by
      rw [inner_sum]
      exact Finset.sum_eq_zero fun i hi => horth a i (fun heq => ha (heq ▸ hi))
    rw [hinner]; ring

/-- Helper: Orthogonal `Summable` criterion in any complete real Hilbert space:
if `v : ι → E` is pairwise orthogonal and `Summable (fun i => ‖v i‖ ^ 2)`, then `Summable v`. -/
private lemma summable_of_orth_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {ι : Type*} (v : ι → E)
    (horth : ∀ i j, i ≠ j → ⟪v i, v j⟫_ℝ = 0)
    (hsq : Summable (fun i => ‖v i‖ ^ 2)) :
    Summable v := by
  rw [summable_iff_vanishing_norm]
  intro ε hε
  have hsq_van := (summable_iff_vanishing_norm.mp hsq) (ε ^ 2 / 2) (by positivity)
  obtain ⟨s, hs⟩ := hsq_van
  refine ⟨s, fun t ht => ?_⟩
  have hsum_nn : 0 ≤ ∑ i ∈ t, ‖v i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hle : ∑ i ∈ t, ‖v i‖ ^ 2 < ε ^ 2 / 2 := by
    have h := hs t ht
    rwa [Real.norm_eq_abs, abs_of_nonneg hsum_nn] at h
  have hnorm_sq : ‖∑ i ∈ t, v i‖ ^ 2 < ε ^ 2 := by
    rw [norm_finset_sum_sq_of_orth v horth t]
    nlinarith
  nlinarith [norm_nonneg (∑ i ∈ t, v i)]

/-- Smooth `H10Box3 L hL` Dirichlet sine eigenmode `dirSineH10 L hL n`. -/
def dirSineH10 {L : ℝ} (hL : 0 < L) (n : Fin 3 → ℕ) : H10Box3 L hL :=
  ⟨embH1 L hL (dirSine3D L n) ((dirSine3D_contDiff L n).of_le (by simp)),
    embH1_mem_H10Box3 hL ((dirSine3D_contDiff L n).of_le (by simp))
      (dirSine3D_vanishesBoxBdry hL n)⟩

/-- Exact gradient-pairing identity for a Dirichlet sine mode `dirSine3D L n` against any `C¹`
function `φ` vanishing on `∂Q_L`:
`∫_{Q_L} ∇(dirSine3D L n) · ∇φ = (dirEig3D L n) * dirSineCoeff L φ n`. -/
lemma grad_inner_dirSine3D_eq {L : ℝ} (hL : 0 < L) (n : Fin 3 → ℕ)
    {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ_bdry : VanishesBoxBdryR L φ) :
    ⟪h1GradLp L (embH1 L hL (dirSine3D L n) ((dirSine3D_contDiff L n).of_le (by simp))),
      h1GradLp L (embH1 L hL φ hφ)⟫_ℝ = dirEig3D L n * dirSineCoeff L φ n := by
  have hinner_eq :
      ⟪h1GradLp L (embH1 L hL (dirSine3D L n) ((dirSine3D_contDiff L n).of_le (by simp))),
        h1GradLp L (embH1 L hL φ hφ)⟫_ℝ =
      ∫ x in boxSetND b3 L, ∑ j : Fin 3, gradVec (dirSine3D L n) x j * gradVec φ x j := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [h1GradLp_embH1_coeFn L hL (dirSine3D L n)
        ((dirSine3D_contDiff L n).of_le (by simp)),
      h1GradLp_embH1_coeFn L hL φ hφ] with x h1 h2
    rw [h1, h2, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [hinner_eq]
  have hgd : ∀ (f : R3 → ℝ) (x : R3) (j : Fin 3), gradVec f x j = dirDerivR b3 j f x :=
    fun f x j => by simp [gradVec, dirDerivR, b3, EuclideanSpace.basisFun_apply]
  have hrew : (fun x : R3 => ∑ j : Fin 3, gradVec (dirSine3D L n) x j * gradVec φ x j) =
      fun x => ∑ j : Fin 3, dirDerivR b3 j (dirSine3D L n) x * dirDerivR b3 j φ x :=
    funext fun x => Finset.sum_congr rfl fun j _ => by rw [hgd, hgd]
  rw [hrew]
  have hF : ∀ j : Fin 3, ContDiff ℝ 1 (dirDerivR b3 j (dirSine3D L n)) := fun j => by
    unfold dirDerivR
    exact (ContinuousLinearMap.apply ℝ ℝ (b3 j)).contDiff.comp
      ((dirSine3D_contDiff L n).fderiv_right (by simp))
  rw [box_div_ibp_C1 hL hF hφ hφ_bdry, ← integral_neg]
  have hsum_lap : (fun x : R3 =>
      -((∑ j : Fin 3, dirDerivR b3 j (dirDerivR b3 j (dirSine3D L n)) x) * φ x)) =
      fun x => dirEig3D L n * (φ x * dirSine3D L n x) := funext fun x => by
    have hlap : ∑ j : Fin 3, dirDerivR b3 j (dirDerivR b3 j (dirSine3D L n)) x =
        laplacianR (dirSine3D L n) x := rfl
    rw [hlap, laplacianR_dirSine3D L n x]; ring
  rw [hsum_lap, integral_const_mul]
  rfl

/-- Exact `H¹`-inner product orthogonality of `dirSineH10 L hL n` and `dirSineH10 L hL m`:
`⟪dirSineH10 L hL n, dirSineH10 L hL m⟫_ℝ = if n = m then 1 + dirEig3D L n else 0`. -/
lemma inner_dirSineH10 {L : ℝ} (hL : 0 < L) (n m : Fin 3 → ℕ) :
    ⟪dirSineH10 hL n, dirSineH10 hL m⟫_ℝ = if n = m then 1 + dirEig3D L n else 0 := by
  have hsplit : ⟪dirSineH10 hL n, dirSineH10 hL m⟫_ℝ =
      ⟪h1ValLp L (dirSineH10 hL n).1, h1ValLp L (dirSineH10 hL m).1⟫_ℝ +
      ⟪h1GradLp L (dirSineH10 hL n).1, h1GradLp L (dirSineH10 hL m).1⟫_ℝ := by
    -- Polarization of `h1_norm_sq_eq`:
    have h1 := h1_norm_sq_eq L ((dirSineH10 hL n).1 + (dirSineH10 hL m).1)
    have h2 := h1_norm_sq_eq L ((dirSineH10 hL n).1 - (dirSineH10 hL m).1)
    simp only [h1ValNormSq, h1GradNormSq, map_add, map_sub] at h1 h2
    rw [norm_add_sq_real, norm_add_sq_real, norm_add_sq_real] at h1
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real] at h2
    change ⟪(dirSineH10 hL n).1, (dirSineH10 hL m).1⟫_ℝ = _
    linarith
  rw [hsplit]
  have hval : ⟪h1ValLp L (dirSineH10 hL n).1, h1ValLp L (dirSineH10 hL m).1⟫_ℝ =
      if n = m then 1 else 0 := by
    have h1 := h1ValNormSq_embH1 hL (u := dirSine3D L n + dirSine3D L m)
      (((dirSine3D_contDiff L n).of_le (by simp)).add ((dirSine3D_contDiff L m).of_le (by simp)))
    have h2 := h1ValNormSq_embH1 hL (u := dirSine3D L n - dirSine3D L m)
      (((dirSine3D_contDiff L n).of_le (by simp)).sub ((dirSine3D_contDiff L m).of_le (by simp)))
    rw [embH1_add hL ((dirSine3D_contDiff L n).of_le (by simp))
      ((dirSine3D_contDiff L m).of_le (by simp))] at h1
    rw [embH1_sub hL ((dirSine3D_contDiff L n).of_le (by simp))
      ((dirSine3D_contDiff L m).of_le (by simp))] at h2
    simp only [h1ValNormSq, map_add, map_sub, Pi.add_apply, Pi.sub_apply] at h1 h2
    rw [norm_add_sq_real] at h1
    rw [norm_sub_sq_real] at h2
    have hdiff : (∫ x in boxSetND b3 L, (dirSine3D L n x + dirSine3D L m x) ^ 2) -
        (∫ x in boxSetND b3 L, (dirSine3D L n x - dirSine3D L m x) ^ 2) =
        4 * ∫ x in boxSetND b3 L, dirSine3D L n x * dirSine3D L m x := by
      rw [← integral_sub
        (integrableOn_boxSetND_of_continuousR b3 L
          (f := fun x => (dirSine3D L n x + dirSine3D L m x) ^ 2)
          (((dirSine3D_contDiff L n).continuous.add (dirSine3D_contDiff L m).continuous).pow 2))
        (integrableOn_boxSetND_of_continuousR b3 L
          (f := fun x => (dirSine3D L n x - dirSine3D L m x) ^ 2)
          (((dirSine3D_contDiff L n).continuous.sub (dirSine3D_contDiff L m).continuous).pow 2))]
      have hfn : (fun x : R3 => (dirSine3D L n x + dirSine3D L m x) ^ 2 -
          (dirSine3D L n x - dirSine3D L m x) ^ 2) =
          fun x => 4 * (dirSine3D L n x * dirSine3D L m x) := funext fun x => by ring
      rw [hfn, integral_const_mul]
    have h4 : 4 * ⟪h1ValLp L (dirSineH10 hL n).1, h1ValLp L (dirSineH10 hL m).1⟫_ℝ =
        4 * ∫ x in boxSetND b3 L, dirSine3D L n x * dirSine3D L m x := by
      dsimp only [dirSineH10]; linarith
    rw [integral_dirSine3D_mul hL n m] at h4
    linarith
  have hgrad : ⟪h1GradLp L (dirSineH10 hL n).1, h1GradLp L (dirSineH10 hL m).1⟫_ℝ =
      if n = m then dirEig3D L n else 0 := by
    dsimp only [dirSineH10]
    rw [grad_inner_dirSine3D_eq hL n ((dirSine3D_contDiff L m).of_le (by simp))
      (dirSine3D_vanishesBoxBdry hL m)]
    unfold dirSineCoeff
    have hcomm : (fun x : R3 => dirSine3D L m x * dirSine3D L n x) =
        fun x => dirSine3D L n x * dirSine3D L m x := funext fun x => mul_comm _ _
    rw [hcomm, integral_dirSine3D_mul hL n m]
    split_ifs <;> ring
  rw [hval, hgrad]
  split_ifs <;> ring

/-- **Weak `H¹₀(Q_L)` Dirichlet Green's Operator `dirichletGreenH10 L hL f`:**
Orthogonal `H¹₀`-convergent Dirichlet sine series `∑' n, (c_n(f) / λ_n) • dirSineH10 hL n`. -/
def dirichletGreenH10 {L : ℝ} (hL : 0 < L) (f : R3 → ℝ) : H10Box3 L hL :=
  ∑' n : Fin 3 → ℕ, (dirSineCoeff L f n / dirEig3D L n) • dirSineH10 hL n

/-- `H¹₀`-convergence of the orthogonal series defining `dirichletGreenH10 L hL f`. -/
theorem hasSum_dirichletGreenH10 {L : ℝ} (hL : 0 < L) {f : R3 → ℝ} (hf : Continuous f) :
    HasSum (fun n : Fin 3 → ℕ => (dirSineCoeff L f n / dirEig3D L n) • dirSineH10 hL n)
      (dirichletGreenH10 hL f) := by
  have : CompleteSpace (H10Box3 L hL) := (isClosed_H10Box3 L hL).completeSpace_coe
  have hsum : Summable (fun n : Fin 3 → ℕ =>
    (dirSineCoeff L f n / dirEig3D L n) • dirSineH10 hL n) := by
    refine summable_of_orth_sq _ (fun n m hnm => ?_) ?_
    · rw [inner_smul_left, inner_smul_right, inner_dirSineH10 hL n m]; simp [hnm]
    · -- `‖(c_n / λ_n) • ψ_n‖² = c_n² * (1 + λ_n) / λ_n² ≤ c_n² * (λ_0⁻¹ + 1) * λ_0⁻¹`:
      set lam0 : ℝ := 3 * (Real.pi / L) ^ 2
      have hlam0_pos : 0 < lam0 := by dsimp only [lam0]; positivity
      have hlam_ge : ∀ n : Fin 3 → ℕ, lam0 ≤ dirEig3D L n := fun n => by
        unfold dirEig3D; dsimp only [lam0]
        have h0 : (1 : ℝ) ≤ ((n 0 : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) (n 0)]
        have h1 : (1 : ℝ) ≤ ((n 1 : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) (n 1)]
        have h2 : (1 : ℝ) ≤ ((n 2 : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) (n 2)]
        nlinarith [sq_nonneg (Real.pi / L)]
      refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_)
        ((dirSine3D_bessel hL hf).summable.mul_left ((lam0⁻¹ + 1) * lam0⁻¹))
      have hnorm_sq : ‖(dirSineCoeff L f n / dirEig3D L n) • dirSineH10 hL n‖ ^ 2 =
          (dirSineCoeff L f n) ^ 2 * ((dirEig3D L n)⁻¹ + 1) * (dirEig3D L n)⁻¹ := by
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← real_inner_self_eq_norm_sq,
          inner_dirSineH10 hL n n]
        simp only [↓reduceIte]
        have hpos := (dirEig3D_pos hL n).ne'
        field_simp [hpos]
      rw [hnorm_sq]
      have hinv_le : (dirEig3D L n)⁻¹ ≤ lam0⁻¹ := inv_anti₀ hlam0_pos (hlam_ge n)
      have hpos_inv : 0 ≤ (dirEig3D L n)⁻¹ := inv_nonneg.mpr (dirEig3D_pos hL n).le
      have hprod_le : ((dirEig3D L n)⁻¹ + 1) * (dirEig3D L n)⁻¹ ≤ (lam0⁻¹ + 1) * lam0⁻¹ :=
        mul_le_mul (by linarith) hinv_le hpos_inv (by positivity)
      calc dirSineCoeff L f n ^ 2 * ((dirEig3D L n)⁻¹ + 1) * (dirEig3D L n)⁻¹
          = ((dirEig3D L n)⁻¹ + 1) * (dirEig3D L n)⁻¹ * dirSineCoeff L f n ^ 2 := by ring
        _ ≤ (lam0⁻¹ + 1) * lam0⁻¹ * dirSineCoeff L f n ^ 2 :=
            mul_le_mul_of_nonneg_right hprod_le (sq_nonneg _)
  exact hsum.hasSum

/-- **Exact Weak Poisson Identity on ALL of `H10Box3 L hL`:**
For every continuous `f : R3 → ℝ` and every `φ ∈ H10Box3 L hL`,
`⟪h1GradLp L (dirichletGreenH10 hL f).1, h1GradLp L φ.1⟫_ℝ = ⟪f_Lp, h1ValLp L φ.1⟫_ℝ`! -/
theorem dirichletGreenH10_weak_poisson {L : ℝ} (hL : 0 < L) {f : R3 → ℝ} (hf : Continuous f)
    (φ : H10Box3 L hL) :
    ⟪h1GradLp L (dirichletGreenH10 hL f).1, h1GradLp L φ.1⟫_ℝ =
      ⟪(memLp_two_μBox3_of_continuous L hf).toLp f, h1ValLp L φ.1⟫_ℝ := by
  -- Use `H10Box3_closed_prop`: both sides are continuous in `φ ∈ H10Box3 L hL`, so it suffices
  -- to verify the equality on `φ = embH1 L hL ψ hψ` with `ψ ∈ C¹` vanishing on `∂Q_L`!
  let u : H1Box3 L := (dirichletGreenH10 hL f).1
  let fLp : Lp ℝ 2 (μBox3 L) := (memLp_two_μBox3_of_continuous L hf).toLp f
  have hclosed : IsClosed {w : H1Box3 L |
      ⟪h1GradLp L u, h1GradLp L w⟫_ℝ = ⟪fLp, h1ValLp L w⟫_ℝ} := by
    exact isClosed_eq
      ((continuous_const.inner (h1GradLp L).continuous))
      ((continuous_const.inner (h1ValLp L).continuous))
  exact H10Box3_closed_prop hL hclosed (fun ψ hψ hψ_bdry => by
    have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
    let T : H10Box3 L hL →L[ℝ] ℝ :=
      (innerSL ℝ (h1GradLp L (embH1 L hL ψ hψ1))).comp
        ((h1GradLp L).comp (H10Box3 L hL).subtypeL)
    have hsum_T := (hasSum_dirichletGreenH10 hL hf).mapL T
    have hT_eq : T (dirichletGreenH10 hL f) =
        ⟪h1GradLp L u, h1GradLp L (embH1 L hL ψ hψ1)⟫_ℝ := by
      dsimp only [T, u, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
        Submodule.subtype_apply, innerSL_apply_apply]
      exact real_inner_comm _ _
    have hterm : ∀ n : Fin 3 → ℕ,
        dirSineCoeff L f n * dirSineCoeff L ψ n =
          T ((dirSineCoeff L f n / dirEig3D L n) • dirSineH10 hL n) := fun n => by
      rw [map_smul, smul_eq_mul]
      dsimp only [T, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
        Submodule.subtype_apply, innerSL_apply_apply]
      rw [real_inner_comm]
      dsimp only [dirSineH10]
      rw [grad_inner_dirSine3D_eq hL n hψ1 hψ_bdry]
      have hpos := (dirEig3D_pos hL n).ne'
      field_simp [hpos]
    have hsum_parseval := dirSine3D_parseval hL hf hψ.continuous
    have hlhs_eq : ⟪h1GradLp L u, h1GradLp L (embH1 L hL ψ hψ1)⟫_ℝ =
        ∫ x in boxSetND b3 L, f x * ψ x := by
      rw [← hT_eq]
      exact (hsum_T.congr_fun hterm).unique hsum_parseval
    have hrhs_eq : ⟪fLp, h1ValLp L (embH1 L hL ψ hψ1)⟫_ℝ = ∫ x in boxSetND b3 L, f x * ψ x := by
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_two_μBox3_of_continuous L hf).coeFn_toLp,
        h1ValLp_embH1_ae hL hψ1] with x h1 h2
      rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hlhs_eq, hrhs_eq]) φ.1 φ.2

/-- Exact a.e. identification between the `H¹₀` value `h1ValLp L (dirichletGreenH10 hL f).1` and
the continuous function `dirichletGreenC L f` on `Q_L`! -/
theorem h1ValLp_dirichletGreenH10_eq {L : ℝ} (hL : 0 < L) {f : R3 → ℝ} (hf : Continuous f) :
    h1ValLp L (dirichletGreenH10 hL f).1 =
      (memLp_two_μBox3_of_continuous L (continuous_dirichletGreenC hL hf)).toLp
        (dirichletGreenC L f) := by
  -- Both elements lie in `L²(μBox3 L)` and have identical `L²` inner product with every `dirSine3D
  -- L m`
  -- (or even directly: `h1ValLp L (dirichletGreenH10 hL f).1 = ∑' n, (c_n/λ_n) • toLp (dirSine3D L
  -- n)`
  -- and uniform convergence of `dirichletGreenC L f` implies `L²` convergence to the same `tsum`!).
  let gLp : Lp ℝ 2 (μBox3 L) :=
    (memLp_two_μBox3_of_continuous L (continuous_dirichletGreenC hL hf)).toLp (dirichletGreenC L f)
  let V : H10Box3 L hL →L[ℝ] Lp ℝ 2 (μBox3 L) := (h1ValLp L).comp (H10Box3 L hL).subtypeL
  have hsum1 : HasSum
      (fun n : Fin 3 → ℕ => (dirSineCoeff L f n / dirEig3D L n) •
        h1ValLp L (dirSineH10 hL n).1)
      (h1ValLp L (dirichletGreenH10 hL f).1) := by
    have h := (hasSum_dirichletGreenH10 hL hf).mapL V
    exact h.congr_fun fun n => by simp [V]
  -- Prove `HasSum ... gLp` directly from the uniform-norm majorant `‖(c_n/λ_n) • φ_n‖_{L²} =
  -- |c_n/λ_n|`:
  have hsum2 : HasSum
      (fun n : Fin 3 → ℕ => (dirSineCoeff L f n / dirEig3D L n) •
        h1ValLp L (dirSineH10 hL n).1) gLp := by
    -- Show `gLp` is the limit of finite partial sums `∑ n ∈ s, (c_n/λ_n) • φ_n` in `L²(μBox3 L)`:
    rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
    intro ε hε
    have hmaj := (summable_abs_dirSineCoeff_div_eig hL hf).mul_right (Real.sqrt (2 / L) ^ 3)
    have hvol_nn : 0 ≤ Real.sqrt (L ^ 3) := Real.sqrt_nonneg _
    have hvol_pos : 0 < Real.sqrt (L ^ 3) := Real.sqrt_pos.mpr (pow_pos hL 3)
    obtain ⟨s₀, hs₀⟩ := (summable_iff_vanishing_norm.mp hmaj) (ε / (2 * Real.sqrt (L ^ 3)))
      (by positivity)
    refine ⟨s₀, fun s hs => ?_⟩
    rw [dist_eq_norm]
    -- Pointwise bound on `∑_{n ∈ s} (c_n/λ_n) φ_n(x) - dirichletGreenC L f x`:
    have hpw : ∀ x : R3,
        |(∑ n ∈ s, (dirSineCoeff L f n / dirEig3D L n) * dirSine3D L n x) -
          dirichletGreenC L f x| ≤ ε / (2 * Real.sqrt (L ^ 3)) := fun x => by
      have hsumm_x : Summable (fun n : Fin 3 → ℕ =>
          (dirSineCoeff L f n / dirEig3D L n) * dirSine3D L n x) :=
        Summable.of_norm_bounded hmaj fun n => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_dirSine3D_le hL n x) (abs_nonneg _)
      have hdiff_eq : dirichletGreenC L f x -
          ∑ n ∈ s, (dirSineCoeff L f n / dirEig3D L n) * dirSine3D L n x =
          ∑' n : ((↑s : Set (Fin 3 → ℕ))ᶜ : Set (Fin 3 → ℕ)),
            (dirSineCoeff L f n.1 / dirEig3D L n.1) * dirSine3D L n.1 x := by
        unfold dirichletGreenC
        have h := hsumm_x.sum_add_tsum_compl (s := s)
        linarith
      rw [abs_sub_comm, hdiff_eq]
      have hcompl_maj : Summable (fun n : ((↑s : Set (Fin 3 → ℕ))ᶜ : Set (Fin 3 → ℕ)) =>
          |dirSineCoeff L f n.1 / dirEig3D L n.1| * Real.sqrt (2 / L) ^ 3) :=
        hmaj.subtype _
      have hcompl_x : Summable (fun n : ((↑s : Set (Fin 3 → ℕ))ᶜ : Set (Fin 3 → ℕ)) =>
          (dirSineCoeff L f n.1 / dirEig3D L n.1) * dirSine3D L n.1 x) :=
        hsumm_x.subtype _
      have hle1 : |∑' n : ((↑s : Set (Fin 3 → ℕ))ᶜ : Set (Fin 3 → ℕ)),
          (dirSineCoeff L f n.1 / dirEig3D L n.1) * dirSine3D L n.1 x| ≤
          ∑' n : ((↑s : Set (Fin 3 → ℕ))ᶜ : Set (Fin 3 → ℕ)),
            |dirSineCoeff L f n.1 / dirEig3D L n.1| * Real.sqrt (2 / L) ^ 3 := by
        have hnt := norm_tsum_le_tsum_norm hcompl_x.norm
        simp only [Real.norm_eq_abs] at hnt
        exact hnt.trans (Summable.tsum_le_tsum
          (fun n => by rw [abs_mul]
                       exact mul_le_mul_of_nonneg_left (abs_dirSine3D_le hL n.1 x) (abs_nonneg _))
          hcompl_x.abs hcompl_maj)
      have hle2 : ∑' n : ((↑s : Set (Fin 3 → ℕ))ᶜ : Set (Fin 3 → ℕ)),
          |dirSineCoeff L f n.1 / dirEig3D L n.1| * Real.sqrt (2 / L) ^ 3 ≤
          ε / (2 * Real.sqrt (L ^ 3)) := by
        refine le_of_tendsto hcompl_maj.hasSum (Filter.Eventually.of_forall fun t => ?_)
        let t' : Finset (Fin 3 → ℕ) := t.map ⟨Subtype.val, Subtype.val_injective⟩
        have hdisj : Disjoint t' s₀ := by
          rw [Finset.disjoint_left]
          intro a ha ha0
          obtain ⟨⟨b, hb⟩, _, rfl⟩ := Finset.mem_map.mp ha
          exact hb (Finset.mem_coe.mpr (hs ha0))
        have hsum_t := hs₀ t' hdisj
        have heq_t : ∑ x ∈ t, |dirSineCoeff L f x.1 / dirEig3D L x.1| * Real.sqrt (2 / L) ^ 3 =
            ∑ x ∈ t', |dirSineCoeff L f x / dirEig3D L x| * Real.sqrt (2 / L) ^ 3 := by
          simp [t']
        rw [heq_t]
        have hnn : 0 ≤ ∑ x ∈ t', |dirSineCoeff L f x / dirEig3D L x| * Real.sqrt (2 / L) ^ 3 :=
          Finset.sum_nonneg fun _ _ => by positivity
        rw [Real.norm_eq_abs, abs_of_nonneg hnn] at hsum_t
        exact hsum_t.le
      exact hle1.trans hle2
    -- Convert pointwise bound `M = ε / (2 √(L³))` on `Q_L` to `L²(μBox3 L)` norm bound `≤ ε / 2 <
    -- ε`:
    have hfn_sub : ((∑ n ∈ s,
      (dirSineCoeff L f n / dirEig3D L n) • h1ValLp L (dirSineH10 hL n).1) - gLp :
        Lp ℝ 2 (μBox3 L)) =ᵐ[μBox3 L]
        fun x => (∑ n ∈ s, (dirSineCoeff L f n / dirEig3D L n) * dirSine3D L n x) -
          dirichletGreenC L f x := by
      have hsum_ae : ∀ t : Finset (Fin 3 → ℕ),
          (∑ n ∈ t, (dirSineCoeff L f n / dirEig3D L n) • h1ValLp L (dirSineH10 hL n).1 :
            Lp ℝ 2 (μBox3 L)) =ᵐ[μBox3 L]
          fun x => ∑ n ∈ t, (dirSineCoeff L f n / dirEig3D L n) * dirSine3D L n x := by
        intro t
        induction t using Finset.induction_on with
        | empty =>
          filter_upwards [Lp.coeFn_zero ℝ 2 (μBox3 L)] with x hx
          simpa using hx
        | insert a t ha ih =>
          rw [Finset.sum_insert ha]
          filter_upwards [
            Lp.coeFn_add ((dirSineCoeff L f a / dirEig3D L a) • h1ValLp L (dirSineH10 hL a).1)
              (∑ n ∈ t, (dirSineCoeff L f n / dirEig3D L n) • h1ValLp L (dirSineH10 hL n).1),
            Lp.coeFn_smul (dirSineCoeff L f a / dirEig3D L a) (h1ValLp L (dirSineH10 hL a).1),
            h1ValLp_embH1_ae hL ((dirSine3D_contDiff L a).of_le (by simp)), ih] with x h1 h2 h3 h4
          rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h4]
          dsimp only [dirSineH10]
          rw [h3, Finset.sum_insert ha]
      filter_upwards [
        Lp.coeFn_sub (∑ n ∈ s, (dirSineCoeff L f n / dirEig3D L n) • h1ValLp L (dirSineH10 hL n).1)
          gLp,
        hsum_ae s,
        (memLp_two_μBox3_of_continuous L (continuous_dirichletGreenC hL hf)).coeFn_toLp]
        with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    have hnorm_sq : ‖(∑ n ∈ s,
      (dirSineCoeff L f n / dirEig3D L n) • h1ValLp L (dirSineH10 hL n).1) -
        gLp‖ ^ 2 ≤ (ε / 2) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      have hint_eq : ∫ x, ⟪((∑ n ∈ s, (dirSineCoeff L f n / dirEig3D L n) •
            h1ValLp L (dirSineH10 hL n).1) - gLp) x,
          ((∑ n ∈ s, (dirSineCoeff L f n / dirEig3D L n) •
            h1ValLp L (dirSineH10 hL n).1) - gLp) x⟫_ℝ ∂μBox3 L =
          ∫ x in boxSetND b3 L,
            ((∑ n ∈ s, (dirSineCoeff L f n / dirEig3D L n) * dirSine3D L n x) -
              dirichletGreenC L f x) ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [hfn_sub] with x hx
        rw [hx, RCLike.inner_apply, conj_trivial, sq]
      rw [hint_eq]
      have hcont_diff : Continuous (fun x : R3 =>
          ((∑ n ∈ s, (dirSineCoeff L f n / dirEig3D L n) * dirSine3D L n x) -
            dirichletGreenC L f x) ^ 2) := by
        refine ((sl_cont_finset_sum s fun n _ =>
          continuous_const.mul (dirSine3D_contDiff L n).continuous).sub
            (continuous_dirichletGreenC hL hf)).pow 2
      have hle_int := setIntegral_mono_on
        (integrableOn_boxSetND_of_continuousR b3 L hcont_diff)
        (integrableOn_boxSetND_of_continuousR b3 L continuous_const)
        (measurableSet_boxSetND b3 L)
        (fun x _ => by
          have h := hpw x
          have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
          rwa [sq_abs] at hsq)
      have hvol : ∫ _x in boxSetND b3 L, (ε / (2 * Real.sqrt (L ^ 3))) ^ 2 = (ε / 2) ^ 2 := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, volume_boxSetND b3 hL,
          ENNReal.toReal_ofReal (by positivity), div_pow, mul_pow,
          Real.sq_sqrt (by positivity)]
        field_simp [hL.ne']
      linarith
    nlinarith [norm_nonneg
      ((∑ n ∈ s, (dirSineCoeff L f n / dirEig3D L n) • h1ValLp L (dirSineH10 hL n).1) - gLp)]
  exact hsum1.unique hsum2

end DirichletGreen3D

section WeakSemilinearSolver3D

/-- Continuous coordinatewise projection `clampBox3 L : R3 → R3` onto `closedBox3 L = [-L/2,
L/2]³`. -/
def clampBox3 (L : ℝ) (x : R3) : R3 :=
  WithLp.toLp 2 (fun j : Fin 3 => max (-L / 2) (min (L / 2) (x j)))

lemma continuous_clampBox3 (L : ℝ) : Continuous (clampBox3 L) := by
  unfold clampBox3
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    (continuous_pi fun j =>
      continuous_const.max (continuous_const.min (EuclideanSpace.proj (𝕜 := ℝ) j).continuous))

/-- Compactness instance for `closedBox3 L`, equipping `C(closedBox3 L, ℝ)` with the Banach
sup-norm structure (`NormedAddCommGroup`, `CompleteSpace`). -/
instance compactSpace_closedBox3 (L : ℝ) : CompactSpace (closedBox3 L) :=
  isCompact_iff_compactSpace.mp (isCompact_closedBox3 L)

lemma clampBox3_mem {L : ℝ} (hL : 0 < L) (x : R3) : clampBox3 L x ∈ closedBox3 L :=
  sl_mem_closedBox3_of_coord fun j =>
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

lemma clampBox3_eq_self {L : ℝ} {x : R3} (hx : x ∈ closedBox3 L) : clampBox3 L x = x := by
  ext j
  have hj := sl_mem_closedBox3_coord hx j
  simp only [clampBox3, WithLp.ofLp_toLp, min_eq_right hj.2, max_eq_right hj.1]

/-- Continuous extension of `v ∈ C(closedBox3 L, ℝ)` to all of `R3` via `clampBox3 L`. -/
def extBox3 {L : ℝ} (hL : 0 < L) (v : C(closedBox3 L, ℝ)) (x : R3) : ℝ :=
  v ⟨clampBox3 L x, clampBox3_mem hL x⟩

lemma continuous_extBox3 {L : ℝ} (hL : 0 < L) (v : C(closedBox3 L, ℝ)) :
    Continuous (extBox3 hL v) :=
  v.continuous.comp ((continuous_clampBox3 L).subtype_mk (clampBox3_mem hL))

lemma extBox3_eq_on {L : ℝ} (hL : 0 < L) (v : C(closedBox3 L, ℝ)) {x : R3}
    (hx : x ∈ closedBox3 L) :
    extBox3 hL v x = v ⟨x, hx⟩ := by
  unfold extBox3
  congr 1; exact Subtype.ext (clampBox3_eq_self hx)

lemma abs_extBox3_le_norm {L : ℝ} (hL : 0 < L) (v : C(closedBox3 L, ℝ)) (x : R3) :
    |extBox3 hL v x| ≤ ‖v‖ := by
  have h := ContinuousMap.norm_coe_le_norm v ⟨clampBox3 L x, clampBox3_mem hL x⟩
  simpa [extBox3, Real.norm_eq_abs] using h

/-- Explicit `C(closedBox3 L) → C(closedBox3 L)` operator norm bound for `G₀`:
`dirGreenSupConst L := dirGreenLinfConst L * √(L³)`. -/
def dirGreenSupConst (L : ℝ) : ℝ := dirGreenLinfConst L * Real.sqrt (L ^ 3)

lemma dirGreenSupConst_nonneg (L : ℝ) : 0 ≤ dirGreenSupConst L :=
  mul_nonneg (dirGreenLinfConst_nonneg L) (Real.sqrt_nonneg _)

/-- Restriction of `dirichletGreenC L f` to `C(closedBox3 L, ℝ)` for any continuous `f : R3 → ℝ`. -/
def dirichletGreenCB {L : ℝ} (hL : 0 < L) (f : R3 → ℝ) (hf : Continuous f) :
    C(closedBox3 L, ℝ) :=
  ⟨fun x => dirichletGreenC L f x.1, (continuous_dirichletGreenC hL hf).comp continuous_subtype_val⟩

/-- Sup-norm bound on `dirichletGreenCB`: if `|f x| ≤ M` on `closedBox3 L` (with `0 ≤ M`),
then `‖dirichletGreenCB hL f hf‖ ≤ dirGreenSupConst L * M`. -/
lemma norm_dirichletGreenCB_le {L M : ℝ} (hL : 0 < L) (hM : 0 ≤ M) {f : R3 → ℝ} (hf : Continuous f)
    (hfb : ∀ x ∈ closedBox3 L, |f x| ≤ M) :
    ‖dirichletGreenCB hL f hf‖ ≤ dirGreenSupConst L * M := by
  refine (ContinuousMap.norm_le _ (mul_nonneg (dirGreenSupConst_nonneg L) hM)).mpr fun x => ?_
  rw [Real.norm_eq_abs]
  have h1 := abs_dirichletGreenC_le hL hf x.1
  have hL2 : ∫ y in boxSetND b3 L, f y ^ 2 ≤ L ^ 3 * M ^ 2 := by
    have hle := setIntegral_mono_on
      (integrableOn_boxSetND_of_continuousR b3 L (f := fun y => f y ^ 2) (hf.pow 2))
      (integrableOn_boxSetND_of_continuousR b3 L continuous_const)
      (measurableSet_boxSetND b3 L)
      (fun y hy => by
        have h := hfb y (boxSetND_subset_closedBox3 L hy)
        have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
        rwa [sq_abs] at hsq)
    have hvol : ∫ _y in boxSetND b3 L, M ^ 2 = L ^ 3 * M ^ 2 := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, volume_boxSetND b3 hL,
        ENNReal.toReal_ofReal (by positivity)]
    linarith
  have hrt : Real.sqrt (∫ y in boxSetND b3 L, f y ^ 2) ≤ Real.sqrt (L ^ 3) * M := by
    calc Real.sqrt (∫ y in boxSetND b3 L, f y ^ 2)
        ≤ Real.sqrt (L ^ 3 * M ^ 2) := Real.sqrt_le_sqrt hL2
      _ = Real.sqrt (L ^ 3) * Real.sqrt (M ^ 2) := Real.sqrt_mul (by positivity) _
      _ = Real.sqrt (L ^ 3) * M := by rw [Real.sqrt_sq hM]
  unfold dirGreenSupConst
  calc |dirichletGreenC L f x.1|
      ≤ dirGreenLinfConst L * Real.sqrt (∫ y in boxSetND b3 L, f y ^ 2) := h1
    _ ≤ dirGreenLinfConst L * (Real.sqrt (L ^ 3) * M) :=
        mul_le_mul_of_nonneg_left hrt (dirGreenLinfConst_nonneg L)
    _ = _ := by ring

/-- **Realizable Weak Harmonic Lift (`C(closedBox3 L)` realization)** for any `C²` trace `g`:
`weakHarmLiftC L g x = g x + dirichletGreenC L (laplacianR g) x`. -/
def weakHarmLiftC (L : ℝ) (g : R3 → ℝ) (x : R3) : ℝ :=
  g x + dirichletGreenC L (laplacianR g) x

/-- **Realizable Weak Harmonic Lift (`H1Box3 L` realization)** for any `C²` trace `g`:
`weakHarmLiftH1 hL g hg = embH1 L hL g (hg.of_le _) + (dirichletGreenH10 hL (laplacianR g)).1`. -/
def weakHarmLiftH1 {L : ℝ} (hL : 0 < L) (g : R3 → ℝ) (hg : ContDiff ℝ 2 g) : H1Box3 L :=
  embH1 L hL g (hg.of_le (by norm_num)) + (dirichletGreenH10 hL (laplacianR g)).1

lemma continuous_laplacianR_of_contDiff2 {g : R3 → ℝ} (hg : ContDiff ℝ 2 g) :
    Continuous (laplacianR g) := by
  unfold laplacianR
  refine sl_cont_finset_sum Finset.univ fun j _ => ?_
  have hd1 : ContDiff ℝ 1 (dirDerivR b3 j g) := by
    unfold dirDerivR
    exact (ContinuousLinearMap.apply ℝ ℝ (b3 j)).contDiff.comp
      (hg.fderiv_right (by norm_num))
  unfold dirDerivR
  exact (ContinuousLinearMap.apply ℝ ℝ (b3 j)).continuous.comp (hd1.continuous_fderiv (by norm_num))

lemma continuous_weakHarmLiftC {L : ℝ} (hL : 0 < L) {g : R3 → ℝ} (hg : ContDiff ℝ 2 g) :
    Continuous (weakHarmLiftC L g) :=
  hg.continuous.add (continuous_dirichletGreenC hL (continuous_laplacianR_of_contDiff2 hg))

lemma weakHarmLiftH1_sub_mem {L : ℝ} (hL : 0 < L) {g : R3 → ℝ} (hg : ContDiff ℝ 2 g) :
    weakHarmLiftH1 hL g hg - embH1 L hL g (hg.of_le (by norm_num)) ∈ H10Box3 L hL := by
  unfold weakHarmLiftH1
  simp

lemma weakHarmLiftH1_harmonic {L : ℝ} (hL : 0 < L) {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (φ : H10Box3 L hL) :
    ⟪h1GradLp L (weakHarmLiftH1 hL g hg), h1GradLp L φ.1⟫_ℝ = 0 := by
  unfold weakHarmLiftH1
  rw [map_add, inner_add_left,
    dirichletGreenH10_weak_poisson hL (continuous_laplacianR_of_contDiff2 hg) φ]
  -- Show `⟪h1GradLp L (embH1 g), h1GradLp L φ.1⟫ = -⟪(laplacianR g)_Lp, h1ValLp L φ.1⟫` by
  -- `H10Box3_closed_prop`:
  let lapLp : Lp ℝ 2 (μBox3 L) :=
    (memLp_two_μBox3_of_continuous L (continuous_laplacianR_of_contDiff2 hg)).toLp (laplacianR g)
  have hclosed : IsClosed {w : H1Box3 L |
      ⟪h1GradLp L (embH1 L hL g (hg.of_le (by norm_num))), h1GradLp L w⟫_ℝ +
        ⟪lapLp, h1ValLp L w⟫_ℝ = 0} :=
    isClosed_eq ((continuous_const.inner (h1GradLp L).continuous).add
      (continuous_const.inner (h1ValLp L).continuous)) continuous_const
  exact H10Box3_closed_prop hL hclosed (fun ψ hψ hψ_bdry => by
    have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
    have hgrad : ⟪h1GradLp L (embH1 L hL g (hg.of_le (by norm_num))),
        h1GradLp L (embH1 L hL ψ hψ1)⟫_ℝ =
        -(∫ x in boxSetND b3 L, laplacianR g x * ψ x) := by
      have hinner_eq : ⟪h1GradLp L (embH1 L hL g (hg.of_le (by norm_num))),
          h1GradLp L (embH1 L hL ψ hψ1)⟫_ℝ =
          ∫ x in boxSetND b3 L, ∑ j : Fin 3, gradVec g x j * gradVec ψ x j := by
        rw [MeasureTheory.L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [h1GradLp_embH1_coeFn L hL g (hg.of_le (by norm_num)),
          h1GradLp_embH1_coeFn L hL ψ hψ1] with x h1 h2
        rw [h1, h2, EuclideanSpace.inner_eq_star_dotProduct]
        simp only [dotProduct, star_trivial]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [hinner_eq]
      have hgd : ∀ (f : R3 → ℝ) (x : R3) (j : Fin 3), gradVec f x j = dirDerivR b3 j f x :=
        fun f x j => by simp [gradVec, dirDerivR, b3, EuclideanSpace.basisFun_apply]
      have hrew : (fun x : R3 => ∑ j : Fin 3, gradVec g x j * gradVec ψ x j) =
          fun x => ∑ j : Fin 3, dirDerivR b3 j g x * dirDerivR b3 j ψ x :=
        funext fun x => Finset.sum_congr rfl fun j _ => by rw [hgd, hgd]
      rw [hrew]
      have hF : ∀ j : Fin 3, ContDiff ℝ 1 (dirDerivR b3 j g) := fun j => by
        unfold dirDerivR
        exact (ContinuousLinearMap.apply ℝ ℝ (b3 j)).contDiff.comp
          (hg.fderiv_right (by norm_num))
      rw [box_div_ibp_C1 hL hF hψ1 hψ_bdry]
      rfl
    have hval : ⟪lapLp, h1ValLp L (embH1 L hL ψ hψ1)⟫_ℝ =
        ∫ x in boxSetND b3 L, laplacianR g x * ψ x := by
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_two_μBox3_of_continuous L
        (continuous_laplacianR_of_contDiff2 hg)).coeFn_toLp,
        h1ValLp_embH1_ae hL hψ1] with x h1 h2
      rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
    linarith) φ.1 φ.2

/-- If `g ∈ C²` is already harmonic on `closedBox3 L` (`∀ x ∈ closedBox3 L, laplacianR g x = 0`),
then `weakHarmLiftC L g = g` and `weakHarmLiftH1 hL g hg = embH1 L hL g _`. -/
lemma weakHarmLiftC_eq_of_harmonic {L : ℝ} (_hL : 0 < L) {g : R3 → ℝ}
    (hharm : ∀ x ∈ closedBox3 L, laplacianR g x = 0) (x : R3) :
    weakHarmLiftC L g x = g x := by
  unfold weakHarmLiftC dirichletGreenC
  have hc0 : ∀ n : Fin 3 → ℕ, dirSineCoeff L (laplacianR g) n = 0 := fun n => by
    unfold dirSineCoeff
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
    rw [hharm y (boxSetND_subset_closedBox3 L hy), zero_mul]
  simp [hc0]

lemma weakHarmLiftH1_eq_of_harmonic {L : ℝ} (hL : 0 < L) {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hharm : ∀ x ∈ closedBox3 L, laplacianR g x = 0) :
    weakHarmLiftH1 hL g hg = embH1 L hL g (hg.of_le (by norm_num)) := by
  unfold weakHarmLiftH1 dirichletGreenH10
  have hc0 : ∀ n : Fin 3 → ℕ, dirSineCoeff L (laplacianR g) n = 0 := fun n => by
    unfold dirSineCoeff
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
    rw [hharm y (boxSetND_subset_closedBox3 L hy), zero_mul]
  simp [hc0]

/-- Elementary telescoping power difference bound: for `m ≥ 1` and `|a|, |b| ≤ B` (`0 ≤ B`),
`|a^m - b^m| ≤ m * B^{m-1} * |a - b|`. -/
lemma abs_pow_sub_pow_le {a b B : ℝ} (hB : 0 ≤ B) (ha : |a| ≤ B) (hb : |b| ≤ B) (m : ℕ) :
    |a ^ m - b ^ m| ≤ (m : ℝ) * B ^ (m - 1) * |a - b| := by
  cases m with
  | zero => simp
  | succ k =>
    rw [Nat.succ_sub_one]
    have hgeom := geom_sum₂_mul a b (k + 1)
    simp only [Nat.add_sub_cancel] at hgeom
    have hsub : a ^ (k + 1) - b ^ (k + 1) =
      (a - b) * ∑ i ∈ Finset.range (k + 1), a ^ i * b ^ (k - i) := by
      linarith
    rw [hsub, abs_mul, mul_comm |a - b|]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    calc |∑ i ∈ Finset.range (k + 1), a ^ i * b ^ (k - i)|
        ≤ ∑ i ∈ Finset.range (k + 1), |a ^ i * b ^ (k - i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range (k + 1), B ^ k := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [abs_mul, abs_pow, abs_pow]
          calc |a| ^ i * |b| ^ (k - i)
              ≤ B ^ i * B ^ (k - i) := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ha i)
                (pow_le_pow_left₀ (abs_nonneg _) hb (k - i)) (pow_nonneg (abs_nonneg _) _)
                (pow_nonneg hB _)
            _ = B ^ (i + (k - i)) := (pow_add B i (k - i)).symm
            _ = B ^ k := by rw [Nat.add_sub_of_le hik]
      _ = ((k + 1 : ℕ) : ℝ) * B ^ k := by simp [Finset.sum_const, nsmul_eq_mul]

/-- Explicit small-trace radius `semilinearRadius L M_q m` ensuring that the fixed-point map
`v ↦ u₀ - G₀(q * v^m)` is a strict `1/2`-contraction on `Metric.closedBall 0 (2 * R)` inside
`C(closedBox3 L, ℝ)` for every `‖u₀‖ ≤ R` and `m ≥ 2`. -/
def semilinearRadius (L M_q : ℝ) (m : ℕ) : ℝ :=
  min (1 / 2 : ℝ) ((4 * ((m : ℝ) + 1) * (M_q + 1) * (dirGreenSupConst L + 1))⁻¹)

lemma semilinearRadius_pos {L M_q : ℝ} (hMq : 0 ≤ M_q) (m : ℕ) :
    0 < semilinearRadius L M_q m := by
  unfold semilinearRadius
  have h1 : 0 < dirGreenSupConst L + 1 := by linarith [dirGreenSupConst_nonneg L]
  have h2 : 0 < M_q + 1 := by linarith
  have h3 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  exact lt_min (by norm_num) (inv_pos.mpr (by positivity))

lemma semilinearRadius_le_half (L M_q : ℝ) (m : ℕ) :
    semilinearRadius L M_q m ≤ 1 / 2 := min_le_left _ _

/-- Key contraction inequality: for `R = semilinearRadius L M_q m` and `m ≥ 2`,
`dirGreenSupConst L * M_q * m * (2 * R)^{m-1} ≤ 1 / 2`. -/
lemma semilinear_contraction_factor_le {L M_q : ℝ} (hMq : 0 ≤ M_q) {m : ℕ} (hm : 2 ≤ m) :
    dirGreenSupConst L * M_q * (m : ℝ) * (2 * semilinearRadius L M_q m) ^ (m - 1) ≤ 1 / 2 := by
  set R := semilinearRadius L M_q m
  have hR_pos : 0 < R := semilinearRadius_pos hMq m
  have h2R_le1 : 2 * R ≤ 1 := by linarith [semilinearRadius_le_half L M_q m]
  have hpow_le : (2 * R) ^ (m - 1) ≤ 2 * R := by
    have hm1 : 1 ≤ m - 1 := by omega
    calc (2 * R) ^ (m - 1)
        ≤ (2 * R) ^ 1 := pow_le_pow_of_le_one (by positivity) h2R_le1 hm1
      _ = 2 * R := pow_one _
  have hR_inv : R ≤ (4 * ((m : ℝ) + 1) * (M_q + 1) * (dirGreenSupConst L + 1))⁻¹ :=
    min_le_right _ _
  have hG_nn := dirGreenSupConst_nonneg L
  have hden_pos : 0 < 4 * ((m : ℝ) + 1) * (M_q + 1) * (dirGreenSupConst L + 1) := by positivity
  have hprod_le : dirGreenSupConst L * M_q * (m : ℝ) ≤
      (dirGreenSupConst L + 1) * (M_q + 1) * ((m : ℝ) + 1) := by
    have h1 : dirGreenSupConst L * M_q ≤ (dirGreenSupConst L + 1) * (M_q + 1) :=
      mul_le_mul (by linarith) (by linarith) hMq (by linarith)
    exact mul_le_mul h1 (by linarith) (Nat.cast_nonneg m) (by positivity)
  calc dirGreenSupConst L * M_q * (m : ℝ) * (2 * R) ^ (m - 1)
      ≤ dirGreenSupConst L * M_q * (m : ℝ) * (2 * R) :=
        mul_le_mul_of_nonneg_left hpow_le (by positivity)
    _ ≤ (dirGreenSupConst L + 1) * (M_q + 1) * ((m : ℝ) + 1) *
          (2 * (4 * ((m : ℝ) + 1) * (M_q + 1) * (dirGreenSupConst L + 1))⁻¹) :=
        mul_le_mul hprod_le (mul_le_mul_of_nonneg_left hR_inv (by norm_num))
          (by positivity) (by positivity)
    _ = 1 / 2 := by field_simp [hden_pos.ne']; ring

/-- **Realizable Banach Fixed-Point Solver for `-Δ u + q u^m = 0` in `C(closedBox3 L, ℝ)`:**
Given `q ∈ C(R3, ℝ)` with `|q| ≤ M_q` on `closedBox3 L`, `m ≥ 2`, and `u₀ ∈ C(closedBox3 L, ℝ)`
with `‖u₀‖ ≤ semilinearRadius L M_q m`, there exists a UNIQUE `u ∈ Metric.closedBall 0 (2 * R)`
satisfying the exact integral equation `u = u₀ - G₀(q * u^m)` on `closedBox3 L`! -/
theorem exists_unique_semilinear_fixedPoint_CB
    {L M_q : ℝ} (hL : 0 < L) (hMq : 0 ≤ M_q) {m : ℕ} (hm : 2 ≤ m)
    {q : R3 → ℝ} (hq_c : Continuous q) (hq_b : ∀ x ∈ closedBox3 L, |q x| ≤ M_q)
    (u₀ : C(closedBox3 L, ℝ)) (hu₀ : ‖u₀‖ ≤ semilinearRadius L M_q m) :
    ∃! u : C(closedBox3 L, ℝ),
      ‖u‖ ≤ 2 * semilinearRadius L M_q m ∧
      ∀ x : closedBox3 L, u x = u₀ x - dirichletGreenC L (fun y =>
        q y * (extBox3 hL u y) ^ m) x.1 := by
  set R := semilinearRadius L M_q m
  have hR_pos : 0 < R := semilinearRadius_pos hMq m
  -- Work on the closed ball `B = {v : C(closedBox3 L, ℝ) // ‖v‖ ≤ 2 * R}` (complete metric space):
  let B : Set C(closedBox3 L, ℝ) := Metric.closedBall 0 (2 * R)
  have hB_closed : IsClosed B := Metric.isClosed_closedBall
  have : CompleteSpace B := hB_closed.completeSpace_coe
  let Traw : C(closedBox3 L, ℝ) → C(closedBox3 L, ℝ) := fun v =>
    u₀ - dirichletGreenCB hL (fun y => q y * (extBox3 hL v y) ^ m)
      (hq_c.mul ((continuous_extBox3 hL v).pow m))
  have hT_mem : ∀ v : C(closedBox3 L, ℝ), v ∈ B → Traw v ∈ B := by
    intro v hv
    rw [Metric.mem_closedBall, dist_zero_right] at hv ⊢
    have hgb : ‖dirichletGreenCB hL (fun y => q y * (extBox3 hL v y) ^ m)
        (hq_c.mul ((continuous_extBox3 hL v).pow m))‖ ≤ R := by
      have h1 := norm_dirichletGreenCB_le hL (M := M_q * (2 * R) ^ m) (by positivity)
        (f := fun y => q y * (extBox3 hL v y) ^ m)
        (hq_c.mul ((continuous_extBox3 hL v).pow m))
        (fun y hy => by
          rw [abs_mul, abs_pow]
          have hv_le : |extBox3 hL v y| ≤ 2 * R := (abs_extBox3_le_norm hL v y).trans hv
          exact mul_le_mul (hq_b y hy) (pow_le_pow_left₀ (abs_nonneg _) hv_le m)
            (pow_nonneg (abs_nonneg _) m) hMq)
      have hfac := semilinear_contraction_factor_le (L := L) hMq hm
      have hpow_split : (2 * R) ^ m = (2 * R) ^ (m - 1) * (2 * R) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
      have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      have hGM_nn : 0 ≤ dirGreenSupConst L * M_q := mul_nonneg (dirGreenSupConst_nonneg L) hMq
      calc ‖dirichletGreenCB hL (fun y => q y * (extBox3 hL v y) ^ m) _‖
          ≤ dirGreenSupConst L * (M_q * (2 * R) ^ m) := h1
        _ = (dirGreenSupConst L * M_q * (2 * R) ^ (m - 1)) * (2 * R) := by rw [hpow_split]; ring
        _ ≤ (dirGreenSupConst L * M_q * (m : ℝ) * (2 * R) ^ (m - 1)) * (2 * R) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            calc dirGreenSupConst L * M_q * (2 * R) ^ (m - 1)
                = dirGreenSupConst L * M_q * 1 * (2 * R) ^ (m - 1) := by ring
              _ ≤ dirGreenSupConst L * M_q * (m : ℝ) * (2 * R) ^ (m - 1) := by
                  gcongr
        _ ≤ (1 / 2) * (2 * R) := mul_le_mul_of_nonneg_right hfac (by positivity)
        _ = R := by ring
    calc ‖Traw v‖
        = ‖u₀ - dirichletGreenCB hL (fun y => q y * (extBox3 hL v y) ^ m) _‖ := rfl
      _ ≤ ‖u₀‖ + ‖dirichletGreenCB hL (fun y => q y * (extBox3 hL v y) ^ m) _‖ := norm_sub_le _ _
      _ ≤ R + R := add_le_add hu₀ hgb
      _ = 2 * R := by ring
  let T : B → B := fun v => ⟨Traw v.1, hT_mem v.1 v.2⟩
  have hcontr : ContractingWith (⟨1 / 2, by norm_num⟩ : NNReal) T := by
    refine ⟨NNReal.coe_lt_coe.mp (by norm_num : (1 / 2 : ℝ) < 1),
      LipschitzWith.of_dist_le_mul fun v₁ v₂ => ?_⟩
    change dist (Traw v₁.1) (Traw v₂.1) ≤ (1 / 2 : ℝ) * dist v₁.1 v₂.1
    rw [dist_eq_norm, dist_eq_norm]
    have hv1 : ‖v₁.1‖ ≤ 2 * R := mem_closedBall_zero_iff.mp v₁.2
    have hv2 : ‖v₂.1‖ ≤ 2 * R := mem_closedBall_zero_iff.mp v₂.2
    have hdiff_eq : Traw v₁.1 - Traw v₂.1 =
        dirichletGreenCB hL (fun y => q y * ((extBox3 hL v₂.1 y) ^ m - (extBox3 hL v₁.1 y) ^ m))
          (hq_c.mul (((continuous_extBox3 hL v₂.1).pow m).sub ((continuous_extBox3 hL v₁.1).pow
            m))) := by
      ext x
      simp only [Traw, ContinuousMap.coe_sub, Pi.sub_apply, dirichletGreenCB, ContinuousMap.coe_mk]
      have hsub := dirichletGreenC_sub hL
        (f := fun y => q y * (extBox3 hL v₂.1 y) ^ m)
        (g := fun y => q y * (extBox3 hL v₁.1 y) ^ m)
        (hq_c.mul ((continuous_extBox3 hL v₂.1).pow m))
        (hq_c.mul ((continuous_extBox3 hL v₁.1).pow m)) x.1
      have hmul_sub : (fun y : R3 => q y * ((extBox3 hL v₂.1 y) ^ m - (extBox3 hL v₁.1 y) ^ m)) =
          fun y => q y * (extBox3 hL v₂.1 y) ^ m - q y * (extBox3 hL v₁.1 y) ^ m :=
        funext fun y => mul_sub _ _ _
      rw [hmul_sub, hsub]; ring
    rw [hdiff_eq]
    have hbd := norm_dirichletGreenCB_le hL
      (M := M_q * (m : ℝ) * (2 * R) ^ (m - 1) * ‖v₁.1 - v₂.1‖) (by positivity)
      (f := fun y => q y * ((extBox3 hL v₂.1 y) ^ m - (extBox3 hL v₁.1 y) ^ m))
      (hq_c.mul (((continuous_extBox3 hL v₂.1).pow m).sub ((continuous_extBox3 hL v₁.1).pow m)))
      (fun y hy => by
        rw [abs_mul]
        have h1 : |extBox3 hL v₂.1 y| ≤ 2 * R := (abs_extBox3_le_norm hL v₂.1 y).trans hv2
        have h2 : |extBox3 hL v₁.1 y| ≤ 2 * R := (abs_extBox3_le_norm hL v₁.1 y).trans hv1
        have hp := abs_pow_sub_pow_le (by positivity) h1 h2 m
        have hdv : |extBox3 hL v₂.1 y - extBox3 hL v₁.1 y| ≤ ‖v₁.1 - v₂.1‖ := by
          rw [abs_sub_comm]
          have h := ContinuousMap.norm_coe_le_norm (v₁.1 - v₂.1)
            ⟨clampBox3 L y, clampBox3_mem hL y⟩
          simpa [extBox3, Real.norm_eq_abs] using h
        calc |q y| * |(extBox3 hL v₂.1 y) ^ m - (extBox3 hL v₁.1 y) ^ m|
            ≤ M_q * ((m : ℝ) * (2 * R) ^ (m - 1) * |extBox3 hL v₂.1 y - extBox3 hL v₁.1 y|) :=
              mul_le_mul (hq_b y hy) hp (abs_nonneg _) hMq
          _ ≤ M_q * ((m : ℝ) * (2 * R) ^ (m - 1) * ‖v₁.1 - v₂.1‖) := by gcongr
          _ = _ := by ring)
    have hfac := semilinear_contraction_factor_le (L := L) hMq hm
    calc ‖dirichletGreenCB hL _ _‖
        ≤ dirGreenSupConst L * (M_q * (m : ℝ) * (2 * R) ^ (m - 1) * ‖v₁.1 - v₂.1‖) := hbd
      _ = (dirGreenSupConst L * M_q * (m : ℝ) * (2 * R) ^ (m - 1)) * ‖v₁.1 - v₂.1‖ := by ring
      _ ≤ (1 / 2) * ‖v₁.1 - v₂.1‖ := mul_le_mul_of_nonneg_right hfac (norm_nonneg _)
  have h0_mem : (0 : C(closedBox3 L, ℝ)) ∈ B := by
    rw [Metric.mem_closedBall, dist_self]; positivity
  have : Nonempty B := ⟨⟨0, h0_mem⟩⟩
  let uB : B := hcontr.fixedPoint T
  have hfp : T uB = uB := hcontr.fixedPoint_isFixedPt
  refine ⟨uB.1, ⟨mem_closedBall_zero_iff.mp uB.2, fun x => ?_⟩, ?_⟩
  · have hx := congrArg (fun (w : B) => w.1 x) hfp.symm
    simpa [T, Traw, dirichletGreenCB] using hx
  · intro w ⟨hw_bd, hw_eq⟩
    have hw_mem : w ∈ B := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hw_bd
    have hTw : T ⟨w, hw_mem⟩ = ⟨w, hw_mem⟩ := by
      apply Subtype.ext; ext x
      simpa [T, Traw, dirichletGreenCB] using (hw_eq x).symm
    have heq := hcontr.fixedPoint_unique hTw
    exact congrArg Subtype.val heq

/-- Restriction of `weakHarmLiftC L g` to `C(closedBox3 L, ℝ)`. -/
def weakHarmLiftCB {L : ℝ} (hL : 0 < L) (g : R3 → ℝ) (hg : ContDiff ℝ 2 g) :
    C(closedBox3 L, ℝ) :=
  ⟨fun x => weakHarmLiftC L g x.1, (continuous_weakHarmLiftC hL hg).comp continuous_subtype_val⟩

/-- Unique `C(closedBox3 L, ℝ)` fixed-point solution `u` to `u = u₀ - G₀(q u^m)` for small `C²`
trace `g` with `‖weakHarmLiftCB hL g hg‖ ≤ semilinearRadius L M_q m`. -/
def weakSemilinearSolC
    {L M_q : ℝ} (hL : 0 < L) (hMq : 0 ≤ M_q) {m : ℕ} (hm : 2 ≤ m)
    {q : R3 → ℝ} (hq_c : Continuous q) (hq_b : ∀ x ∈ closedBox3 L, |q x| ≤ M_q)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsmall : ‖weakHarmLiftCB hL g hg‖ ≤ semilinearRadius L M_q m) : C(closedBox3 L, ℝ) :=
  (exists_unique_semilinear_fixedPoint_CB hL hMq hm hq_c hq_b (weakHarmLiftCB hL g hg)
  hsmall).choose

lemma weakSemilinearSolC_norm_le
    {L M_q : ℝ} (hL : 0 < L) (hMq : 0 ≤ M_q) {m : ℕ} (hm : 2 ≤ m)
    {q : R3 → ℝ} (hq_c : Continuous q) (hq_b : ∀ x ∈ closedBox3 L, |q x| ≤ M_q)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsmall : ‖weakHarmLiftCB hL g hg‖ ≤ semilinearRadius L M_q m) :
    ‖weakSemilinearSolC hL hMq hm hq_c hq_b hg hsmall‖ ≤ 2 * semilinearRadius L M_q m :=
  (exists_unique_semilinear_fixedPoint_CB hL hMq hm hq_c hq_b (weakHarmLiftCB hL g hg)
    hsmall).choose_spec.1.1

lemma weakSemilinearSolC_eq
    {L M_q : ℝ} (hL : 0 < L) (hMq : 0 ≤ M_q) {m : ℕ} (hm : 2 ≤ m)
    {q : R3 → ℝ} (hq_c : Continuous q) (hq_b : ∀ x ∈ closedBox3 L, |q x| ≤ M_q)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsmall : ‖weakHarmLiftCB hL g hg‖ ≤ semilinearRadius L M_q m)
    (x : closedBox3 L) :
    weakSemilinearSolC hL hMq hm hq_c hq_b hg hsmall x =
      weakHarmLiftC L g x.1 -
        dirichletGreenC L (fun y => q y *
          (extBox3 hL (weakSemilinearSolC hL hMq hm hq_c hq_b hg hsmall) y) ^ m) x.1 :=
  (exists_unique_semilinear_fixedPoint_CB hL hMq hm hq_c hq_b (weakHarmLiftCB hL g hg)
    hsmall).choose_spec.1.2 x

/-- **Sharp Linear-to-Nonlinear Deviation Bounds:**
For `u = weakSemilinearSolC ... g` and `u₀ = weakHarmLiftCB hL g hg`:
1. `‖u‖ ≤ 2 * ‖u₀‖`,
2. `‖u - u₀‖ ≤ dirGreenSupConst L * M_q * (2 * ‖u₀‖) ^ m`. -/
theorem weakSemilinearSolC_approx_bounds
    {L M_q : ℝ} (hL : 0 < L) (hMq : 0 ≤ M_q) {m : ℕ} (hm : 2 ≤ m)
    {q : R3 → ℝ} (hq_c : Continuous q) (hq_b : ∀ x ∈ closedBox3 L, |q x| ≤ M_q)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsmall : ‖weakHarmLiftCB hL g hg‖ ≤ semilinearRadius L M_q m) :
    let u := weakSemilinearSolC hL hMq hm hq_c hq_b hg hsmall
    let u₀ := weakHarmLiftCB hL g hg
    ‖u‖ ≤ 2 * ‖u₀‖ ∧ ‖u - u₀‖ ≤ dirGreenSupConst L * M_q * (2 * ‖u₀‖) ^ m := by
  intro u u₀
  have hu_le2R : ‖u‖ ≤ 2 * semilinearRadius L M_q m :=
    weakSemilinearSolC_norm_le hL hMq hm hq_c hq_b hg hsmall
  have hdiff_eq : u - u₀ =
      -(dirichletGreenCB hL (fun y => q y * (extBox3 hL u y) ^ m)
        (hq_c.mul ((continuous_extBox3 hL u).pow m))) := by
    ext x
    simp only [ContinuousMap.coe_sub, Pi.sub_apply, ContinuousMap.coe_neg, Pi.neg_apply,
      dirichletGreenCB, ContinuousMap.coe_mk]
    have hx := weakSemilinearSolC_eq hL hMq hm hq_c hq_b hg hsmall x
    change u x - weakHarmLiftC L g x.1 = _
    linarith
  have hdiff_bd : ‖u - u₀‖ ≤ dirGreenSupConst L * M_q * ‖u‖ ^ m := by
    rw [hdiff_eq, norm_neg]
    have h1 := norm_dirichletGreenCB_le hL (M := M_q * ‖u‖ ^ m) (by positivity)
      (f := fun y => q y * (extBox3 hL u y) ^ m)
      (hq_c.mul ((continuous_extBox3 hL u).pow m))
      (fun y hy => by
        rw [abs_mul, abs_pow]
        exact mul_le_mul (hq_b y hy)
          (pow_le_pow_left₀ (abs_nonneg _) (abs_extBox3_le_norm hL u y) m)
          (pow_nonneg (abs_nonneg _) m) hMq)
    linarith
  -- From `‖u‖ ≤ ‖u₀‖ + ‖u - u₀‖` and `dirGreenSupConst L * M_q * ‖u‖^{m-1} ≤ 1/2`:
  have hfac_u : dirGreenSupConst L * M_q * ‖u‖ ^ (m - 1) ≤ 1 / 2 := by
    have hpow_le : ‖u‖ ^ (m - 1) ≤ (2 * semilinearRadius L M_q m) ^ (m - 1) :=
      pow_le_pow_left₀ (norm_nonneg _) hu_le2R (m - 1)
    have hfac := semilinear_contraction_factor_le (L := L) hMq hm
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    have hGM_nn : 0 ≤ dirGreenSupConst L * M_q := mul_nonneg (dirGreenSupConst_nonneg L) hMq
    have hrad_nn : 0 ≤ (2 * semilinearRadius L M_q m) ^ (m - 1) :=
      pow_nonneg (mul_nonneg (by norm_num) (semilinearRadius_pos hMq m).le) _
    calc dirGreenSupConst L * M_q * ‖u‖ ^ (m - 1)
        ≤ dirGreenSupConst L * M_q * (2 * semilinearRadius L M_q m) ^ (m - 1) :=
          mul_le_mul_of_nonneg_left hpow_le hGM_nn
      _ = dirGreenSupConst L * M_q * 1 * (2 * semilinearRadius L M_q m) ^ (m - 1) := by ring
      _ ≤ dirGreenSupConst L * M_q * (m : ℝ) * (2 * semilinearRadius L M_q m) ^ (m - 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_ge1 hGM_nn) hrad_nn
      _ ≤ 1 / 2 := hfac
  have hu_le2u0 : ‖u‖ ≤ 2 * ‖u₀‖ := by
    have htri : ‖u‖ ≤ ‖u₀‖ + ‖u - u₀‖ := by
      simpa using norm_le_insert' u u₀
    have hpow_split : ‖u‖ ^ m = ‖u‖ ^ (m - 1) * ‖u‖ := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
    have hhalf : ‖u - u₀‖ ≤ (1 / 2) * ‖u‖ := by
      calc ‖u - u₀‖
          ≤ dirGreenSupConst L * M_q * ‖u‖ ^ m := hdiff_bd
        _ = (dirGreenSupConst L * M_q * ‖u‖ ^ (m - 1)) * ‖u‖ := by rw [hpow_split]; ring
        _ ≤ (1 / 2) * ‖u‖ := mul_le_mul_of_nonneg_right hfac_u (norm_nonneg _)
    linarith
  refine ⟨hu_le2u0, hdiff_bd.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu_le2u0 m)
    (mul_nonneg (dirGreenSupConst_nonneg L) hMq)

/-- **Realizable Weak `H¹(Q_L)` Semilinear Solution** `u_H1 = weakHarmLiftH1(g) - G₀(q * u^m)`:
lives in `H1Box3 L`, has exact Dirichlet trace `u_H1 - embH1 g ∈ H10Box3 L hL`, agrees a.e. with
`weakSemilinearSolC`, and satisfies the EXACT weak semilinear PDE `-Δ u + q u^m = 0`! -/
def weakSemilinearSolH1
    {L M_q : ℝ} (hL : 0 < L) (hMq : 0 ≤ M_q) {m : ℕ} (hm : 2 ≤ m)
    {q : R3 → ℝ} (hq_c : Continuous q) (hq_b : ∀ x ∈ closedBox3 L, |q x| ≤ M_q)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsmall : ‖weakHarmLiftCB hL g hg‖ ≤ semilinearRadius L M_q m) : H1Box3 L :=
  let u := weakSemilinearSolC hL hMq hm hq_c hq_b hg hsmall
  weakHarmLiftH1 hL g hg - (dirichletGreenH10 hL (fun y => q y * (extBox3 hL u y) ^ m)).1

theorem weakSemilinearSolH1_sub_mem
    {L M_q : ℝ} (hL : 0 < L) (hMq : 0 ≤ M_q) {m : ℕ} (hm : 2 ≤ m)
    {q : R3 → ℝ} (hq_c : Continuous q) (hq_b : ∀ x ∈ closedBox3 L, |q x| ≤ M_q)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsmall : ‖weakHarmLiftCB hL g hg‖ ≤ semilinearRadius L M_q m) :
    weakSemilinearSolH1 hL hMq hm hq_c hq_b hg hsmall - embH1 L hL g (hg.of_le (by norm_num)) ∈
      H10Box3 L hL := by
  unfold weakSemilinearSolH1
  have hEq : weakHarmLiftH1 hL g hg -
      (dirichletGreenH10 hL (fun y => q y *
        (extBox3 hL (weakSemilinearSolC hL hMq hm hq_c hq_b hg hsmall) y) ^ m)).1 -
      embH1 L hL g (hg.of_le (by norm_num)) =
      (weakHarmLiftH1 hL g hg - embH1 L hL g (hg.of_le (by norm_num))) -
      (dirichletGreenH10 hL (fun y => q y *
        (extBox3 hL (weakSemilinearSolC hL hMq hm hq_c hq_b hg hsmall) y) ^ m)).1 := by abel
  rw [hEq]
  exact Submodule.sub_mem _ (weakHarmLiftH1_sub_mem hL hg) (dirichletGreenH10 hL _).2

/-- **Exact Weak Semilinear PDE (`-Δ u + q u^m = 0`) for ALL `φ ∈ H10Box3 L hL`:** -/
theorem weakSemilinearSolH1_weak_pde
    {L M_q : ℝ} (hL : 0 < L) (hMq : 0 ≤ M_q) {m : ℕ} (hm : 2 ≤ m)
    {q : R3 → ℝ} (hq_c : Continuous q) (hq_b : ∀ x ∈ closedBox3 L, |q x| ≤ M_q)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsmall : ‖weakHarmLiftCB hL g hg‖ ≤ semilinearRadius L M_q m)
    (φ : H10Box3 L hL) :
    let u := weakSemilinearSolC hL hMq hm hq_c hq_b hg hsmall
    let f : R3 → ℝ := fun y => q y * (extBox3 hL u y) ^ m
    ⟪h1GradLp L (weakSemilinearSolH1 hL hMq hm hq_c hq_b hg hsmall), h1GradLp L φ.1⟫_ℝ +
      ⟪(memLp_two_μBox3_of_continuous L (hq_c.mul ((continuous_extBox3 hL u).pow m))).toLp f,
        h1ValLp L φ.1⟫_ℝ = 0 := by
  intro u f
  unfold weakSemilinearSolH1
  rw [map_sub, inner_sub_left, weakHarmLiftH1_harmonic hL hg φ,
    dirichletGreenH10_weak_poisson hL (f := f) (hq_c.mul ((continuous_extBox3 hL u).pow m)) φ]
  ring

/-- **Realizable Weak `H¹` Nonlinear Semilinear Dirichlet-to-Neumann Pairing:**
`weakSemilinearDtN(g, h) := ∫_{Q_L} ∇u_g · ∇h + ∫_{Q_L} q · u_g^m · h dx`.
Depends ONLY on the boundary traces of `g` and `h` (trace-invariant in `h` by the weak PDE)! -/
def weakSemilinearDtN
    {L M_q : ℝ} (hL : 0 < L) (hMq : 0 ≤ M_q) {m : ℕ} (hm : 2 ≤ m)
    {q : R3 → ℝ} (hq_c : Continuous q) (hq_b : ∀ x ∈ closedBox3 L, |q x| ≤ M_q)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsmall : ‖weakHarmLiftCB hL g hg‖ ≤ semilinearRadius L M_q m)
    (h : H1Box3 L) : ℝ :=
  let u := weakSemilinearSolC hL hMq hm hq_c hq_b hg hsmall
  let f : R3 → ℝ := fun y => q y * (extBox3 hL u y) ^ m
  ⟪h1GradLp L (weakSemilinearSolH1 hL hMq hm hq_c hq_b hg hsmall), h1GradLp L h⟫_ℝ +
    ⟪(memLp_two_μBox3_of_continuous L (hq_c.mul ((continuous_extBox3 hL u).pow m))).toLp f,
      h1ValLp L h⟫_ℝ

/-- Exact trace invariance of `weakSemilinearDtN` in the test function `h`:
if `h₁ - h₂ ∈ H10Box3 L hL`, then `weakSemilinearDtN ... h₁ = weakSemilinearDtN ... h₂`. -/
theorem weakSemilinearDtN_congr_test
    {L M_q : ℝ} (hL : 0 < L) (hMq : 0 ≤ M_q) {m : ℕ} (hm : 2 ≤ m)
    {q : R3 → ℝ} (hq_c : Continuous q) (hq_b : ∀ x ∈ closedBox3 L, |q x| ≤ M_q)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsmall : ‖weakHarmLiftCB hL g hg‖ ≤ semilinearRadius L M_q m)
    {h₁ h₂ : H1Box3 L} (hd : h₁ - h₂ ∈ H10Box3 L hL) :
    weakSemilinearDtN hL hMq hm hq_c hq_b hg hsmall h₁ =
      weakSemilinearDtN hL hMq hm hq_c hq_b hg hsmall h₂ := by
  have hpde := weakSemilinearSolH1_weak_pde hL hMq hm hq_c hq_b hg hsmall ⟨h₁ - h₂, hd⟩
  unfold weakSemilinearDtN
  dsimp only at hpde ⊢
  rw [map_sub, map_sub, inner_sub_right, inner_sub_right] at hpde
  linarith

/-- **EXACT Harmonic-Test Integral Formula for `weakSemilinearDtN`:**
For ANY harmonic `C²` test function `h` (`∀ x ∈ closedBox3 L, laplacianR h x = 0`),
`weakSemilinearDtN(g, embH1 h) = ⟪∇(weakHarmLiftH1 g), ∇(embH1 h)⟫ + ∫_{Q_L} q(x) u_g(x)^m h(x) dx`!
In particular, the linear part `⟪∇(weakHarmLiftH1 g), ∇(embH1 h)⟫` is PURELY LINEAR in `g`,
and the nonlinear part is the EXACT volume integral `∫_{Q_L} q u_g^m h`! -/
theorem weakSemilinearDtN_harmonic_test_eq
    {L M_q : ℝ} (hL : 0 < L) (hMq : 0 ≤ M_q) {m : ℕ} (hm : 2 ≤ m)
    {q : R3 → ℝ} (hq_c : Continuous q) (hq_b : ∀ x ∈ closedBox3 L, |q x| ≤ M_q)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsmall : ‖weakHarmLiftCB hL g hg‖ ≤ semilinearRadius L M_q m)
    {h : R3 → ℝ} (hh : ContDiff ℝ 2 h) (hharm : ∀ x ∈ closedBox3 L, laplacianR h x = 0) :
    let u := weakSemilinearSolC hL hMq hm hq_c hq_b hg hsmall
    weakSemilinearDtN hL hMq hm hq_c hq_b hg hsmall (embH1 L hL h (hh.of_le (by norm_num))) =
      ⟪h1GradLp L (weakHarmLiftH1 hL g hg), h1GradLp L (embH1 L hL h (hh.of_le (by norm_num)))⟫_ℝ +
        ∫ x in boxSetND b3 L, q x * (extBox3 hL u x) ^ m * h x := by
  intro u
  unfold weakSemilinearDtN weakSemilinearSolH1
  dsimp only
  rw [map_sub, inner_sub_left]
  -- Key orthogonality: `⟪∇(dirichletGreenH10 f), ∇(embH1 h)⟫ = 0` because `h` is harmonic!
  have horth : ⟪h1GradLp L (dirichletGreenH10 hL (fun y => q y * (extBox3 hL u y) ^ m)).1,
      h1GradLp L (embH1 L hL h (hh.of_le (by norm_num)))⟫_ℝ = 0 := by
    rw [real_inner_comm, ← weakHarmLiftH1_eq_of_harmonic hL hh hharm]
    exact weakHarmLiftH1_harmonic hL hh (dirichletGreenH10 hL _)
  have hint : ⟪(memLp_two_μBox3_of_continuous L (hq_c.mul ((continuous_extBox3 hL u).pow m))).toLp
      (fun y => q y * (extBox3 hL u y) ^ m),
      h1ValLp L (embH1 L hL h (hh.of_le (by norm_num)))⟫_ℝ =
      ∫ x in boxSetND b3 L, q x * (extBox3 hL u x) ^ m * h x := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_two_μBox3_of_continuous L (f := fun y => q y * (extBox3 hL u y) ^ m)
      (hq_c.mul ((continuous_extBox3 hL u).pow m))).coeFn_toLp,
      h1ValLp_embH1_ae hL (hh.of_le (by norm_num))] with x h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [horth, sub_zero, hint]

end WeakSemilinearSolver3D

section HigherOrderLinearization3D

/-- Alternating sum over subsets containing `T ⊆ Finset.univ` inside `Finset (Fin m)`:
`∑_{S : Finset (Fin m), T ⊆ S} (-1)^{m - |S|} = if T = Finset.univ then 1 else 0`. -/
private lemma alternating_sum_supersets (m : ℕ) (T : Finset (Fin m)) :
    ∑ S : Finset (Fin m), (if T ⊆ S then (-1 : ℝ) ^ (m - S.card) else 0) =
      if T = Finset.univ then 1 else 0 := by
  by_cases hT : T = Finset.univ
  · subst hT
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single (Finset.univ : Finset (Fin m))]
    · simp
    · intro S _ hne
      have hnot : ¬(Finset.univ ⊆ S) := fun hsub =>
        hne (Finset.eq_univ_iff_forall.mpr fun x => hsub (Finset.mem_univ x))
      simp [hnot]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hT, ↓reduceIte]
    have hTc : Tᶜ.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun he =>
      hT (by simpa using congrArg compl he)
    -- Biject `{S | T ⊆ S}` with `Finset.powerset Tᶜ` via `U ↦ T ∪ U`:
    have hfilter : ∑ S : Finset (Fin m), (if T ⊆ S then (-1 : ℝ) ^ (m - S.card) else 0) =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => T ⊆ S), (-1 : ℝ) ^ (m - S.card) := by
      rw [Finset.sum_filter]
    rw [hfilter]
    have hbij : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => T ⊆ S),
        (-1 : ℝ) ^ (m - S.card) =
        ∑ U ∈ Tᶜ.powerset, (-1 : ℝ) ^ (Tᶜ.card - U.card) := by
      refine Finset.sum_bij (fun S _ => S \ T) (fun S hS => ?_) (fun S₁ h₁ S₂ h₂ heq => ?_)
        (fun U hU => ?_) (fun S hS => ?_)
      · rw [Finset.mem_powerset]
        intro x hx
        rw [Finset.mem_compl]
        exact (Finset.mem_sdiff.mp hx).2
      · have h1 := (Finset.mem_filter.mp h₁).2
        have h2 := (Finset.mem_filter.mp h₂).2
        rw [← Finset.union_sdiff_of_subset h1, ← Finset.union_sdiff_of_subset h2, heq]
      · refine ⟨T ∪ U, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left⟩, ?_⟩
        have hdisj : Disjoint T U :=
          Finset.disjoint_left.mpr fun x hxT hxU =>
            (Finset.mem_compl.mp (Finset.mem_powerset.mp hU hxU)) hxT
        exact Finset.union_sdiff_cancel_left hdisj
      · have hsub := (Finset.mem_filter.mp hS).2
        have hcard_sdiff : (S \ T).card = S.card - T.card := Finset.card_sdiff_of_subset hsub
        have hcard_compl : Tᶜ.card = m - T.card := by
          rw [Finset.card_compl, Fintype.card_fin]
        have hle_TS : T.card ≤ S.card := Finset.card_le_card hsub
        have hle_Sm : S.card ≤ m := by
          simpa using Finset.card_le_univ S
        have hexp : m - S.card = Tᶜ.card - (S \ T).card := by
          rw [hcard_sdiff, hcard_compl]; omega
        rw [hexp]
    rw [hbij]
    -- Binomial theorem `(1 + (-1))^{|Tᶜ|} = 0`:
    have hbinom : ∑ U ∈ Tᶜ.powerset, (-1 : ℝ) ^ (Tᶜ.card - U.card) = (1 + (-1 : ℝ)) ^ Tᶜ.card := by
      have h := add_pow (1 : ℝ) (-1 : ℝ) Tᶜ.card
      rw [Finset.sum_powerset_apply_card (f := fun k => (-1 : ℝ) ^ (Tᶜ.card - k))]
      rw [h]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [nsmul_eq_mul, one_pow, one_mul, mul_comm]
    rw [hbinom, add_neg_cancel, zero_pow hTc.card_pos.ne']

/-- **Exact Combinatorial Inclusion-Exclusion Polarization Identity (for every `m : ℕ`):**
`∑_{S ⊆ Fin m} (-1)^{m - |S|} (∑_{j ∈ S} a_j)^m = m! * ∏_{j : Fin m} a_j`. -/
theorem fin_inclusion_exclusion_pow (m : ℕ) (a : Fin m → ℝ) :
    ∑ S : Finset (Fin m), (-1 : ℝ) ^ (m - S.card) * (∑ j ∈ S, a j) ^ m =
      (m.factorial : ℝ) * ∏ j : Fin m, a j := by
  -- Expand `(∑_{j ∈ S} a j)^m = ∑_{f : Fin m → Fin m} (if ∀ i, f i ∈ S then ∏ i, a (f i) else 0)`:
  have hexp : ∀ S : Finset (Fin m),
      (∑ j ∈ S, a j) ^ m =
        ∑ f : Fin m → Fin m, if (Finset.univ.image f) ⊆ S then ∏ i : Fin m, a (f i) else 0 := by
    intro S
    rw [show (∑ j ∈ S, a j) ^ m = ∏ _i : Fin m, ∑ j : S, a j.1 by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.sum_coe_sort S]]
    rw [Fintype.prod_sum (fun (_ : Fin m) (j : S) => a j.1)]
    -- Rewrite via indicator on `Fin m → Fin m`:
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun (g : Fin m → S) _ => fun i => (g i).1)
      (fun g _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact (g i).2⟩)
      (fun g₁ _ g₂ _ heq => funext fun i => Subtype.ext (congrFun heq i))
      (fun f hf => by
        have hsub := (Finset.mem_filter.mp hf).2
        refine ⟨fun i => ⟨f i, hsub (Finset.mem_image_of_mem f (Finset.mem_univ i))⟩,
          Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  simp_rw [hexp, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ f : Fin m → Fin m,
      ∑ S : Finset (Fin m), (-1 : ℝ) ^ (m - S.card) *
          (if Finset.univ.image f ⊆ S then ∏ i : Fin m, a (f i) else 0) =
        if Function.Surjective f then ∏ j : Fin m, a j else 0 := by
    intro f
    have hpull : ∑ S : Finset (Fin m), (-1 : ℝ) ^ (m - S.card) *
        (if Finset.univ.image f ⊆ S then ∏ i : Fin m, a (f i) else 0) =
        (∑ S : Finset (Fin m), if Finset.univ.image f ⊆ S then (-1 : ℝ) ^ (m - S.card) else 0) *
          ∏ i : Fin m, a (f i) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun S _ => by split_ifs <;> ring
    rw [hpull, alternating_sum_supersets m (Finset.univ.image f)]
    have hiff : Finset.univ.image f = Finset.univ ↔ Function.Surjective f := by
      constructor
      · intro h y
        have hy : y ∈ Finset.univ.image f := h.symm ▸ Finset.mem_univ y
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
        exact ⟨x, rfl⟩
      · intro h
        ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
        exact h y
    by_cases hsurj : Function.Surjective f
    · simp only [hiff.mpr hsurj, hsurj, ↓reduceIte, one_mul]
      have hbij : Function.Bijective f :=
        Finite.injective_iff_surjective.mpr hsurj |> fun hi => ⟨hi, hsurj⟩
      exact Fintype.prod_equiv (Equiv.ofBijective f hbij) (fun i => a (f i)) a (fun _ => rfl)
    · simp [mt hiff.mp hsurj, hsurj]
  simp_rw [hterm]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 1
  -- Count surjective functions `Fin m → Fin m` = `|Equiv.Perm (Fin m)| = m!`:
  have hcard : (Finset.univ.filter (fun f : Fin m → Fin m => Function.Surjective f)).card =
      m.factorial := by
    have hperm : Fintype.card (Equiv.Perm (Fin m)) = m.factorial := by
      rw [Fintype.card_perm, Fintype.card_fin]
    rw [← hperm, ← Finset.card_univ]
    refine Finset.card_bij (fun (f : Fin m → Fin m) hf =>
      Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr (Finset.mem_filter.mp hf).2,
        (Finset.mem_filter.mp hf).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun f₁ _ f₂ _ h => funext fun i => congrArg (fun e : Equiv.Perm (Fin m) => e i) h)
      (fun e _ => ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.surjective⟩, by ext i; rfl⟩)
  exact_mod_cast hcard

/-- **Higher-Order Linearization Stability & Exact Identity for `weakSemilinearDtN` (`m ≥ 2`):**
For ANY two continuous signed potentials `q₁, q₂` with `|q_i| ≤ M_q` on `closedBox3 L`, ANY `m ≥ 2`,
ANY `m +
  1` harmonic `C²` functions `f₀` and `f : Fin m → (R3 → ℝ)` bounded by `B` on `closedBox3 L`,
and ANY `ε > 0` with `ε * m * B ≤ semilinearRadius L M_q m`, if the two nonlinear DtN maps differ by
at most `δ ≥ 0` on the `2^m` subset-sum traces `g_S = ε ∑_{j ∈ S} f_j` paired against `f₀`:
`|∫_{Q_L} (q₁ - q₂) f₀ (∏_j f_j) dx| ≤ (2^m / (m! * ε^m)) * δ + C_lin * ε^{m-1}`
where `C_lin = (2^m / m!) * 2 * L³ * M_q * B * (m * dirGreenSupConst L * M_q * (2 * m * B)^{2m -
1})`! -/
theorem semilinear_higher_order_linearization_bound
    {L M_q B ε δ : ℝ} (hL : 0 < L) (hMq : 0 ≤ M_q) (hB : 0 ≤ B) (hε : 0 < ε) (_hδ : 0 ≤ δ)
    {m : ℕ} (hm : 2 ≤ m)
    {q₁ q₂ : R3 → ℝ} (hq₁_c : Continuous q₁) (hq₂_c : Continuous q₂)
    (hq₁_b : ∀ x ∈ closedBox3 L, |q₁ x| ≤ M_q) (hq₂_b : ∀ x ∈ closedBox3 L, |q₂ x| ≤ M_q)
    {f₀ : R3 → ℝ} (hf₀_cd : ContDiff ℝ 2 f₀)
    (hf₀_harm : ∀ x ∈ closedBox3 L, laplacianR f₀ x = 0)
    (hf₀_b : ∀ x ∈ closedBox3 L, |f₀ x| ≤ B)
    {f : Fin m → R3 → ℝ} (hf_cd : ∀ j, ContDiff ℝ 2 (f j))
    (hf_harm : ∀ j, ∀ x ∈ closedBox3 L, laplacianR (f j) x = 0)
    (hf_b : ∀ j, ∀ x ∈ closedBox3 L, |f j x| ≤ B)
    (hsmall_eps : ε * (m : ℝ) * B ≤ semilinearRadius L M_q m)
    (hDtN : ∀ S : Finset (Fin m),
      let gS : R3 → ℝ := fun x => ε * ∑ j ∈ S, f j x
      have hgS : ContDiff ℝ 2 gS := contDiff_const.mul (ContDiff.sum fun j _ => hf_cd j)
      have hS_sm : ‖weakHarmLiftCB hL gS hgS‖ ≤ semilinearRadius L M_q m := by
        refine (ContinuousMap.norm_le _ (semilinearRadius_pos hMq m).le).mpr fun x => ?_
        rw [Real.norm_eq_abs]
        have hharmS : ∀ y ∈ closedBox3 L, laplacianR gS y = 0 := fun y hy => by
          -- `laplacianR` is linear on finite sums of `C²` functions:
          have hdir : ∀ i : Fin 3, dirDerivR b3 i (dirDerivR b3 i gS) y =
              ε * ∑ j ∈ S, dirDerivR b3 i (dirDerivR b3 i (f j)) y := by
            intro i
            have hd1 : dirDerivR b3 i gS = fun z => ε * ∑ j ∈ S, dirDerivR b3 i (f j) z := by
              ext z; unfold dirDerivR
              have hfd : HasFDerivAt gS
                  (ε • ∑ j ∈ S, fderiv ℝ (f j) z) z := by
                have hsum : HasFDerivAt (fun w => ∑ j ∈ S, f j w)
                    (∑ j ∈ S, fderiv ℝ (f j) z) z :=
                  HasFDerivAt.fun_sum fun j _ =>
                    ((hf_cd j).differentiable (by norm_num) z).hasFDerivAt
                exact hsum.const_mul ε
              rw [hfd.fderiv]; simp [sum_apply]
            rw [hd1]
            have hfd2 : HasFDerivAt (fun z => ε * ∑ j ∈ S, dirDerivR b3 i (f j) z)
                (ε • ∑ j ∈ S, fderiv ℝ (dirDerivR b3 i (f j)) y) y := by
              have hcd1 : ∀ j, ContDiff ℝ 1 (dirDerivR b3 i (f j)) := fun j => by
                unfold dirDerivR
                exact ((ContinuousLinearMap.apply ℝ ℝ (b3 i)).contDiff).comp
                  ((hf_cd j).fderiv_right (by norm_num))
              have hsum := HasFDerivAt.fun_sum fun j (_ : j ∈ S) =>
                ((hcd1 j).differentiable (by norm_num) y).hasFDerivAt
              exact hsum.const_mul ε
            change (fderiv ℝ (fun z => ε * ∑ j ∈ S, dirDerivR b3 i (f j) z) y) (b3 i) = _
            rw [hfd2.fderiv]; simp [sum_apply, dirDerivR]
          unfold laplacianR
          simp_rw [hdir, ← Finset.mul_sum, Finset.sum_comm (s := Finset.univ) (t := S)]
          have h0 : ∀ j ∈ S, ∑ i : Fin 3, dirDerivR b3 i (dirDerivR b3 i (f j)) y = 0 :=
            fun j _ => hf_harm j y hy
          rw [Finset.sum_eq_zero h0, mul_zero]
        change |weakHarmLiftC L gS x.1| ≤ _
        rw [weakHarmLiftC_eq_of_harmonic hL hharmS x.1]
        dsimp only [gS]
        rw [abs_mul, abs_of_pos hε]
        have hsum_le : |∑ j ∈ S, f j x.1| ≤ (m : ℝ) * B := by
          calc |∑ j ∈ S, f j x.1|
              ≤ ∑ j ∈ S, |f j x.1| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _j ∈ S, B := Finset.sum_le_sum fun j _ => hf_b j x.1 x.2
            _ = (S.card : ℝ) * B := by simp [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (m : ℝ) * B := mul_le_mul_of_nonneg_right
                (by exact_mod_cast (by simpa using Finset.card_le_univ S : S.card ≤ m)) hB
        calc ε * |∑ j ∈ S, f j x.1|
            ≤ ε * ((m : ℝ) * B) := mul_le_mul_of_nonneg_left hsum_le hε.le
          _ = ε * (m : ℝ) * B := by ring
          _ ≤ semilinearRadius L M_q m := hsmall_eps
      |weakSemilinearDtN hL hMq hm hq₁_c hq₁_b hgS hS_sm
          (embH1 L hL f₀ (hf₀_cd.of_le (by norm_num))) -
        weakSemilinearDtN hL hMq hm hq₂_c hq₂_b hgS hS_sm
          (embH1 L hL f₀ (hf₀_cd.of_le (by norm_num)))| ≤ δ) :
    |∫ x in boxSetND b3 L, (q₁ x - q₂ x) * f₀ x * ∏ j : Fin m, f j x| ≤
      ((2 : ℝ) ^ m / ((m.factorial : ℝ) * ε ^ m)) * δ +
        ((2 : ℝ) ^ m / (m.factorial : ℝ)) *
          (2 * L ^ 3 * M_q * B * (m : ℝ) * dirGreenSupConst L * M_q *
            (2 * (m : ℝ) * B) ^ (2 * m - 1)) * ε ^ (m - 1) := by
  -- For each `S : Finset (Fin m)`, apply `weakSemilinearDtN_harmonic_test_eq` so the linear parts
  -- cancel identically, leaving `∫_{Q_L} (q₁ u₁^m - q₂ u₂^m) f₀`:
  have hharmS : ∀ (S : Finset (Fin m)), ∀ y ∈ closedBox3 L,
      laplacianR (fun x => ε * ∑ j ∈ S, f j x) y = 0 := fun S y hy => by
    have hdir : ∀ i : Fin 3, dirDerivR b3 i (dirDerivR b3 i (fun x => ε * ∑ j ∈ S, f j x)) y =
        ε * ∑ j ∈ S, dirDerivR b3 i (dirDerivR b3 i (f j)) y := by
      intro i
      have hd1 : dirDerivR b3 i (fun x => ε * ∑ j ∈ S, f j x) =
          fun z => ε * ∑ j ∈ S, dirDerivR b3 i (f j) z := by
        ext z; unfold dirDerivR
        have hfd : HasFDerivAt (fun x => ε * ∑ j ∈ S, f j x)
            (ε • ∑ j ∈ S, fderiv ℝ (f j) z) z := by
          have hsum : HasFDerivAt (fun w => ∑ j ∈ S, f j w)
              (∑ j ∈ S, fderiv ℝ (f j) z) z :=
            HasFDerivAt.fun_sum fun j _ => ((hf_cd j).differentiable (by norm_num) z).hasFDerivAt
          exact hsum.const_mul ε
        rw [hfd.fderiv]; simp [sum_apply]
      rw [hd1]
      have hfd2 : HasFDerivAt (fun z => ε * ∑ j ∈ S, dirDerivR b3 i (f j) z)
          (ε • ∑ j ∈ S, fderiv ℝ (dirDerivR b3 i (f j)) y) y := by
        have hcd1 : ∀ j, ContDiff ℝ 1 (dirDerivR b3 i (f j)) := fun j => by
          unfold dirDerivR
          exact ((ContinuousLinearMap.apply ℝ ℝ (b3 i)).contDiff).comp
            ((hf_cd j).fderiv_right (by norm_num))
        have hsum := HasFDerivAt.fun_sum fun j (_ : j ∈ S) =>
          ((hcd1 j).differentiable (by norm_num) y).hasFDerivAt
        exact hsum.const_mul ε
      change (fderiv ℝ (fun z => ε * ∑ j ∈ S, dirDerivR b3 i (f j) z) y) (b3 i) = _
      rw [hfd2.fderiv]; simp [sum_apply, dirDerivR]
    unfold laplacianR
    simp_rw [hdir, ← Finset.mul_sum, Finset.sum_comm (s := Finset.univ) (t := S)]
    have h0 : ∀ j ∈ S, ∑ i : Fin 3, dirDerivR b3 i (dirDerivR b3 i (f j)) y = 0 :=
      fun j _ => hf_harm j y hy
    rw [Finset.sum_eq_zero h0, mul_zero]
  have hgS_cd : ∀ S : Finset (Fin m), ContDiff ℝ 2 (fun x => ε * ∑ j ∈ S, f j x) :=
    fun S => contDiff_const.mul (ContDiff.sum fun j _ => hf_cd j)
  have hnorm_gS : ∀ S : Finset (Fin m),
      ‖weakHarmLiftCB hL (fun x => ε * ∑ j ∈ S, f j x) (hgS_cd S)‖ ≤ ε * (m : ℝ) * B := fun S => by
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x => ?_
    rw [Real.norm_eq_abs]
    change |weakHarmLiftC L (fun x => ε * ∑ j ∈ S, f j x) x.1| ≤ _
    rw [weakHarmLiftC_eq_of_harmonic hL (hharmS S) x.1, abs_mul, abs_of_pos hε]
    have hsum_le : |∑ j ∈ S, f j x.1| ≤ (m : ℝ) * B := by
      calc |∑ j ∈ S, f j x.1|
          ≤ ∑ j ∈ S, |f j x.1| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ S, B := Finset.sum_le_sum fun j _ => hf_b j x.1 x.2
        _ = (S.card : ℝ) * B := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (m : ℝ) * B := mul_le_mul_of_nonneg_right
            (by exact_mod_cast (by simpa using Finset.card_le_univ S : S.card ≤ m)) hB
    calc ε * |∑ j ∈ S, f j x.1|
        ≤ ε * ((m : ℝ) * B) := mul_le_mul_of_nonneg_left hsum_le hε.le
      _ = ε * (m : ℝ) * B := by ring
  have hS_sm : ∀ S : Finset (Fin m),
      ‖weakHarmLiftCB hL (fun x => ε * ∑ j ∈ S, f j x) (hgS_cd S)‖ ≤ semilinearRadius L M_q m :=
    fun S => (hnorm_gS S).trans hsmall_eps
  -- Per-subset remainder bound `|∫ (q₁ - q₂) g_S^m f₀ - (Λ₁(g_S, f₀) - Λ₂(g_S, f₀))| ≤ Rem`:
  set Rem : ℝ := 2 * L ^ 3 * M_q * B * (m : ℝ) * dirGreenSupConst L * M_q *
      (2 * (m : ℝ) * B) ^ (2 * m - 1) * ε ^ (2 * m - 1)
  have hperS : ∀ S : Finset (Fin m),
      |∫ x in boxSetND b3 L, (q₁ x - q₂ x) * (ε * ∑ j ∈ S, f j x) ^ m * f₀ x| ≤ δ + Rem := by
    intro S
    let gS : R3 → ℝ := fun x => ε * ∑ j ∈ S, f j x
    let u₁ := weakSemilinearSolC hL hMq hm hq₁_c hq₁_b (hgS_cd S) (hS_sm S)
    let u₂ := weakSemilinearSolC hL hMq hm hq₂_c hq₂_b (hgS_cd S) (hS_sm S)
    have hL1 := weakSemilinearDtN_harmonic_test_eq hL hMq hm hq₁_c hq₁_b (hgS_cd S) (hS_sm S)
      hf₀_cd hf₀_harm
    have hL2 := weakSemilinearDtN_harmonic_test_eq hL hMq hm hq₂_c hq₂_b (hgS_cd S) (hS_sm S)
      hf₀_cd hf₀_harm
    have hDtN_S := hDtN S
    dsimp only at hL1 hL2 hDtN_S
    have hdiff_int : |∫ x in boxSetND b3 L,
        (q₁ x * (extBox3 hL u₁ x) ^ m * f₀ x - q₂ x * (extBox3 hL u₂ x) ^ m * f₀ x)| ≤ δ := by
      rw [integral_sub
        (integrableOn_boxSetND_of_continuousR b3 L
          (f := fun x => q₁ x * (extBox3 hL u₁ x) ^ m * f₀ x)
          ((hq₁_c.mul ((continuous_extBox3 hL u₁).pow m)).mul hf₀_cd.continuous))
        (integrableOn_boxSetND_of_continuousR b3 L
          (f := fun x => q₂ x * (extBox3 hL u₂ x) ^ m * f₀ x)
          ((hq₂_c.mul ((continuous_extBox3 hL u₂).pow m)).mul hf₀_cd.continuous))]
      have heq : (∫ x in boxSetND b3 L, q₁ x * (extBox3 hL u₁ x) ^ m * f₀ x) -
          (∫ x in boxSetND b3 L, q₂ x * (extBox3 hL u₂ x) ^ m * f₀ x) =
          weakSemilinearDtN hL hMq hm hq₁_c hq₁_b (hgS_cd S) (hS_sm S)
            (embH1 L hL f₀ (hf₀_cd.of_le (by norm_num))) -
          weakSemilinearDtN hL hMq hm hq₂_c hq₂_b (hgS_cd S) (hS_sm S)
            (embH1 L hL f₀ (hf₀_cd.of_le (by norm_num))) := by
        rw [hL1, hL2]; ring
      rw [heq]; exact hDtN_S
    -- Bound each `|∫ q_i ((u_i)^m - g_S^m) f₀| ≤ Rem / 2`:
    have hrem_i : ∀ (q : R3 → ℝ) (hq_c : Continuous q) (hq_b : ∀ x ∈ closedBox3 L, |q x| ≤ M_q),
        let u := weakSemilinearSolC hL hMq hm hq_c hq_b (hgS_cd S) (hS_sm S)
        |∫ x in boxSetND b3 L, q x * ((extBox3 hL u x) ^ m - (gS x) ^ m) * f₀ x| ≤ Rem / 2 := by
      intro q hq_c hq_b u
      have happrox := weakSemilinearSolC_approx_bounds hL hMq hm hq_c hq_b (hgS_cd S) (hS_sm S)
      have hu0_le : ‖weakHarmLiftCB hL gS (hgS_cd S)‖ ≤ ε * (m : ℝ) * B := hnorm_gS S
      have hu_le : ‖u‖ ≤ 2 * (ε * (m : ℝ) * B) := happrox.1.trans (by linarith)
      have hdu_le : ‖u - weakHarmLiftCB hL gS (hgS_cd S)‖ ≤
          dirGreenSupConst L * M_q * (2 * (ε * (m : ℝ) * B)) ^ m :=
        happrox.2.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (by linarith) m)
          (mul_nonneg (dirGreenSupConst_nonneg L) hMq))
      have hpw : ∀ x ∈ boxSetND b3 L,
          |q x * ((extBox3 hL u x) ^ m - (gS x) ^ m) * f₀ x| ≤
            M_q * B * (m : ℝ) * dirGreenSupConst L * M_q *
              (2 * (m : ℝ) * B) ^ (2 * m - 1) * ε ^ (2 * m - 1) := fun x hx => by
        have hxcl := boxSetND_subset_closedBox3 L hx
        have hu_x : |extBox3 hL u x| ≤ 2 * (ε * (m : ℝ) * B) :=
          (abs_extBox3_le_norm hL u x).trans hu_le
        have hg_x : |gS x| ≤ 2 * (ε * (m : ℝ) * B) := by
          have h1 : |weakHarmLiftC L gS x| ≤ ‖weakHarmLiftCB hL gS (hgS_cd S)‖ := by
            have := ContinuousMap.norm_coe_le_norm (weakHarmLiftCB hL gS (hgS_cd S)) ⟨x, hxcl⟩
            simpa [weakHarmLiftCB, Real.norm_eq_abs] using this
          rw [weakHarmLiftC_eq_of_harmonic hL (hharmS S) x] at h1
          have hnn : 0 ≤ ε * (m : ℝ) * B := by positivity
          linarith
        have hdu_x : |extBox3 hL u x - gS x| ≤
            dirGreenSupConst L * M_q * (2 * (ε * (m : ℝ) * B)) ^ m := by
          have h1 := ContinuousMap.norm_coe_le_norm (u - weakHarmLiftCB hL gS (hgS_cd S)) ⟨x, hxcl⟩
          rw [ContinuousMap.coe_sub, Pi.sub_apply, Real.norm_eq_abs] at h1
          change |u ⟨x, hxcl⟩ - weakHarmLiftC L gS x| ≤ _ at h1
          rw [← extBox3_eq_on hL u hxcl, weakHarmLiftC_eq_of_harmonic hL (hharmS S) x] at h1
          exact h1.trans hdu_le
        have hpow_diff := abs_pow_sub_pow_le (by positivity) hu_x hg_x m
        have h2m : (2 * (ε * (m : ℝ) * B)) ^ (m - 1) * (2 * (ε * (m : ℝ) * B)) ^ m =
            (2 * (m : ℝ) * B) ^ (2 * m - 1) * ε ^ (2 * m - 1) := by
          rw [← pow_add, show (m - 1) + m = 2 * m - 1 by omega,
            show 2 * (ε * (m : ℝ) * B) = (2 * (m : ℝ) * B) * ε by ring, mul_pow]
        rw [abs_mul, abs_mul]
        calc |q x| * |(extBox3 hL u x) ^ m - (gS x) ^ m| * |f₀ x|
            ≤ M_q * ((m : ℝ) * (2 * (ε * (m : ℝ) * B)) ^ (m - 1) *
                (dirGreenSupConst L * M_q * (2 * (ε * (m : ℝ) * B)) ^ m)) * B := by
              have hmid : |(extBox3 hL u x) ^ m - (gS x) ^ m| ≤
                  (m : ℝ) * (2 * (ε * (m : ℝ) * B)) ^ (m - 1) *
                    (dirGreenSupConst L * M_q * (2 * (ε * (m : ℝ) * B)) ^ m) :=
                hpow_diff.trans (mul_le_mul_of_nonneg_left hdu_x (by positivity))
              have hG_nn := dirGreenSupConst_nonneg L
              exact mul_le_mul (mul_le_mul (hq_b x hxcl) hmid (abs_nonneg _) hMq)
                (hf₀_b x hxcl) (abs_nonneg _) (by positivity)
          _ = M_q * B * (m : ℝ) * dirGreenSupConst L * M_q *
                ((2 * (ε * (m : ℝ) * B)) ^ (m - 1) * (2 * (ε * (m : ℝ) * B)) ^ m) := by ring
          _ = _ := by rw [h2m]; ring
      have hcont_rem : Continuous (fun x : R3 =>
          q x * ((extBox3 hL u x) ^ m - (gS x) ^ m) * f₀ x) :=
        (hq_c.mul (((continuous_extBox3 hL u).pow m).sub ((hgS_cd S).continuous.pow m))).mul
          hf₀_cd.continuous
      have hvol : ∫ _x in boxSetND b3 L,
          M_q * B * (m : ℝ) * dirGreenSupConst L * M_q *
            (2 * (m : ℝ) * B) ^ (2 * m - 1) * ε ^ (2 * m - 1) = Rem / 2 := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, volume_boxSetND b3 hL,
          ENNReal.toReal_ofReal (by positivity)]
        dsimp only [Rem]; ring
      calc |∫ x in boxSetND b3 L, q x * ((extBox3 hL u x) ^ m - (gS x) ^ m) * f₀ x|
          ≤ ∫ x in boxSetND b3 L, |q x * ((extBox3 hL u x) ^ m - (gS x) ^ m) * f₀ x| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _x in boxSetND b3 L,
              M_q * B * (m : ℝ) * dirGreenSupConst L * M_q *
                (2 * (m : ℝ) * B) ^ (2 * m - 1) * ε ^ (2 * m - 1) :=
            setIntegral_mono_on (integrableOn_boxSetND_of_continuousR b3 L hcont_rem.abs)
              (integrableOn_boxSetND_of_continuousR b3 L continuous_const)
              (measurableSet_boxSetND b3 L) hpw
        _ = Rem / 2 := hvol
    have hrem1 := hrem_i q₁ hq₁_c hq₁_b
    have hrem2 := hrem_i q₂ hq₂_c hq₂_b
    -- Combine via triangle inequality:
    have hsplit : ∫ x in boxSetND b3 L, (q₁ x - q₂ x) * (gS x) ^ m * f₀ x =
        (∫ x in boxSetND b3 L,
          (q₁ x * (extBox3 hL u₁ x) ^ m * f₀ x - q₂ x * (extBox3 hL u₂ x) ^ m * f₀ x)) -
        (∫ x in boxSetND b3 L, q₁ x * ((extBox3 hL u₁ x) ^ m - (gS x) ^ m) * f₀ x) +
        (∫ x in boxSetND b3 L, q₂ x * ((extBox3 hL u₂ x) ^ m - (gS x) ^ m) * f₀ x) := by
      have hi1 := integrableOn_boxSetND_of_continuousR b3 L
        (f := fun x => q₁ x * (extBox3 hL u₁ x) ^ m * f₀ x - q₂ x * (extBox3 hL u₂ x) ^ m * f₀ x)
        (((hq₁_c.mul ((continuous_extBox3 hL u₁).pow m)).mul hf₀_cd.continuous).sub
          ((hq₂_c.mul ((continuous_extBox3 hL u₂).pow m)).mul hf₀_cd.continuous))
      have hi2 := integrableOn_boxSetND_of_continuousR b3 L
        (f := fun x => q₁ x * ((extBox3 hL u₁ x) ^ m - (gS x) ^ m) * f₀ x)
        ((hq₁_c.mul (((continuous_extBox3 hL u₁).pow m).sub ((hgS_cd S).continuous.pow m))).mul
          hf₀_cd.continuous)
      have hi3 := integrableOn_boxSetND_of_continuousR b3 L
        (f := fun x => q₂ x * ((extBox3 hL u₂ x) ^ m - (gS x) ^ m) * f₀ x)
        ((hq₂_c.mul (((continuous_extBox3 hL u₂).pow m).sub ((hgS_cd S).continuous.pow m))).mul
          hf₀_cd.continuous)
      have hi12 : IntegrableOn (fun x =>
          (q₁ x * (extBox3 hL u₁ x) ^ m * f₀ x - q₂ x * (extBox3 hL u₂ x) ^ m * f₀ x) -
          q₁ x * ((extBox3 hL u₁ x) ^ m - (gS x) ^ m) * f₀ x) (boxSetND b3 L) volume :=
        hi1.sub hi2
      rw [← integral_sub hi1 hi2, ← integral_add hi12 hi3]
      refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by ring
    rw [hsplit]
    set I0 := ∫ x in boxSetND b3 L,
      (q₁ x * (extBox3 hL u₁ x) ^ m * f₀ x - q₂ x * (extBox3 hL u₂ x) ^ m * f₀ x)
    set I1 := ∫ x in boxSetND b3 L, q₁ x * ((extBox3 hL u₁ x) ^ m - (gS x) ^ m) * f₀ x
    set I2 := ∫ x in boxSetND b3 L, q₂ x * ((extBox3 hL u₂ x) ^ m - (gS x) ^ m) * f₀ x
    have h1 := abs_add_le (I0 - I1) I2
    have h2 := abs_sub I0 I1
    linarith [hdiff_int, hrem1, hrem2]
  -- Sum over all `2^m` subsets `S : Finset (Fin m)` with alternating signs `(-1)^{m - |S|}`:
  have hmain_id :
      ∑ S : Finset (Fin m), (-1 : ℝ) ^ (m - S.card) *
        (∫ x in boxSetND b3 L, (q₁ x - q₂ x) * (ε * ∑ j ∈ S, f j x) ^ m * f₀ x) =
      (ε ^ m * (m.factorial : ℝ)) *
        ∫ x in boxSetND b3 L, (q₁ x - q₂ x) * f₀ x * ∏ j : Fin m, f j x := by
    have hpull : ∀ S : Finset (Fin m),
        (-1 : ℝ) ^ (m - S.card) *
          (∫ x in boxSetND b3 L, (q₁ x - q₂ x) * (ε * ∑ j ∈ S, f j x) ^ m * f₀ x) =
        ∫ x in boxSetND b3 L,
          (-1 : ℝ) ^ (m - S.card) * ((q₁ x - q₂ x) * (ε * ∑ j ∈ S, f j x) ^ m * f₀ x) :=
      fun S => (integral_const_mul _ _).symm
    simp_rw [hpull]
    rw [← sl_integral_finset_sum Finset.univ
      (f := fun (S : Finset (Fin m)) (x : R3) =>
        (-1 : ℝ) ^ (m - S.card) * ((q₁ x - q₂ x) * (ε * ∑ j ∈ S, f j x) ^ m * f₀ x))
      fun S _ => integrableOn_boxSetND_of_continuousR b3 L
        (f := fun x => (-1 : ℝ) ^ (m - S.card) *
          ((q₁ x - q₂ x) * (ε * ∑ j ∈ S, f j x) ^ m * f₀ x))
        (continuous_const.mul (((hq₁_c.sub hq₂_c).mul ((hgS_cd S).continuous.pow m)).mul
          hf₀_cd.continuous))]
    have hfn : (fun x : R3 => ∑ S : Finset (Fin m),
        (-1 : ℝ) ^ (m - S.card) * ((q₁ x - q₂ x) * (ε * ∑ j ∈ S, f j x) ^ m * f₀ x)) =
        fun x => (ε ^ m * (m.factorial : ℝ)) * ((q₁ x - q₂ x) * f₀ x * ∏ j : Fin m, f j x) := by
      ext x
      have hfactor : ∑ S : Finset (Fin m),
          (-1 : ℝ) ^ (m - S.card) * ((q₁ x - q₂ x) * (ε * ∑ j ∈ S, f j x) ^ m * f₀ x) =
          (q₁ x - q₂ x) * f₀ x * ε ^ m *
            ∑ S : Finset (Fin m), (-1 : ℝ) ^ (m - S.card) * (∑ j ∈ S, f j x) ^ m := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => by rw [mul_pow]; ring
      rw [hfactor, fin_inclusion_exclusion_pow m (fun j => f j x)]
      ring
    rw [hfn, integral_const_mul]
  have hsum_bd : |ε ^ m * (m.factorial : ℝ) *
      ∫ x in boxSetND b3 L, (q₁ x - q₂ x) * f₀ x * ∏ j : Fin m, f j x| ≤
      (2 : ℝ) ^ m * (δ + Rem) := by
    rw [← hmain_id]
    calc |∑ S : Finset (Fin m), (-1 : ℝ) ^ (m - S.card) *
            ∫ x in boxSetND b3 L, (q₁ x - q₂ x) * (ε * ∑ j ∈ S, f j x) ^ m * f₀ x|
        ≤ ∑ S : Finset (Fin m), |(-1 : ℝ) ^ (m - S.card) *
            ∫ x in boxSetND b3 L, (q₁ x - q₂ x) * (ε * ∑ j ∈ S, f j x) ^ m * f₀ x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _S : Finset (Fin m), (δ + Rem) := by
          refine Finset.sum_le_sum fun S _ => ?_
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          exact hperS S
      _ = (2 : ℝ) ^ m * (δ + Rem) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hfac_pos : 0 < ε ^ m * (m.factorial : ℝ) := by
    have : 0 < m.factorial := Nat.factorial_pos m
    positivity
  rw [abs_mul, abs_of_pos hfac_pos] at hsum_bd
  have hdiv := (le_div_iff₀' hfac_pos).mpr hsum_bd
  have hexp_rem : ε ^ (2 * m - 1) / ε ^ m = ε ^ (m - 1) := by
    rw [show 2 * m - 1 =
      (m - 1) + m by omega, pow_add, mul_div_cancel_right₀ _ (pow_ne_zero m hε.ne')]
  refine hdiv.trans_eq ?_
  dsimp only [Rem]
  have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hεm_ne : ε ^ m ≠ 0 := pow_ne_zero m hε.ne'
  calc (2 : ℝ) ^ m * (δ + 2 * L ^ 3 * M_q * B * (m : ℝ) * dirGreenSupConst L * M_q *
          (2 * (m : ℝ) * B) ^ (2 * m - 1) * ε ^ (2 * m - 1)) / (ε ^ m * (m.factorial : ℝ))
      = ((2 : ℝ) ^ m / ((m.factorial : ℝ) * ε ^ m)) * δ +
        ((2 : ℝ) ^ m / (m.factorial : ℝ)) *
          (2 * L ^ 3 * M_q * B * (m : ℝ) * dirGreenSupConst L * M_q *
            (2 * (m : ℝ) * B) ^ (2 * m - 1)) * (ε ^ (2 * m - 1) / ε ^ m) := by
        field_simp [hm_ne, hεm_ne]
    _ = _ := by rw [hexp_rem]

end HigherOrderLinearization3D

section SemilinearUniquenessAndLogStability3D

/-- Real harmonic exponential `e^{⟪b, x⟫} cos(⟪a, x⟫)`. -/
def harmCosExp (a b : R3) (x : R3) : ℝ :=
  Real.exp ⟪b, x⟫_ℝ * Real.cos ⟪a, x⟫_ℝ

/-- Real harmonic exponential `e^{⟪b, x⟫} sin(⟪a, x⟫)`. -/
def harmSinExp (a b : R3) (x : R3) : ℝ :=
  Real.exp ⟪b, x⟫_ℝ * Real.sin ⟪a, x⟫_ℝ

lemma contDiff_harmCosExp (a b : R3) : ContDiff ℝ 2 (harmCosExp a b) := by
  unfold harmCosExp
  have ha : ContDiff ℝ 2 (fun x : R3 => ⟪a, x⟫_ℝ) := (innerSL ℝ a).contDiff
  have hb : ContDiff ℝ 2 (fun x : R3 => ⟪b, x⟫_ℝ) := (innerSL ℝ b).contDiff
  exact (Real.contDiff_exp.comp hb).mul (Real.contDiff_cos.comp ha)

lemma contDiff_harmSinExp (a b : R3) : ContDiff ℝ 2 (harmSinExp a b) := by
  unfold harmSinExp
  have ha : ContDiff ℝ 2 (fun x : R3 => ⟪a, x⟫_ℝ) := (innerSL ℝ a).contDiff
  have hb : ContDiff ℝ 2 (fun x : R3 => ⟪b, x⟫_ℝ) := (innerSL ℝ b).contDiff
  exact (Real.contDiff_exp.comp hb).mul (Real.contDiff_sin.comp ha)

lemma dirDerivR_harmCosExp (a b : R3) (j : Fin 3) (x : R3) :
    dirDerivR b3 j (harmCosExp a b) x =
      b j * harmCosExp a b x - a j * harmSinExp a b x := by
  have hline : HasDerivAt (fun t : ℝ => x + t • b3 j) (b3 j) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b3 j)).const_add x
  have hfd0 : HasFDerivAt (harmCosExp a b) (fderiv ℝ (harmCosExp a b) (x + (0 : ℝ) • b3 j))
      (x + (0 : ℝ) • b3 j) := by
    simpa using ((contDiff_harmCosExp a b).differentiable (by norm_num) x).hasFDerivAt
  have hfd := hfd0.comp_hasDerivAt (0 : ℝ) hline
  have hfun : (fun t : ℝ => harmCosExp a b (x + t • b3 j)) =
      fun t => Real.exp (⟪b, x⟫_ℝ + t * b j) * Real.cos (⟪a, x⟫_ℝ + t * a j) := funext fun t => by
    unfold harmCosExp
    have h1 : ⟪b, x + t • b3 j⟫_ℝ = ⟪b, x⟫_ℝ + t * b j := by
      rw [inner_add_right, inner_smul_right, real_inner_comm (b3 j) b, sl_inner_b3 j]
    have h2 : ⟪a, x + t • b3 j⟫_ℝ = ⟪a, x⟫_ℝ + t * a j := by
      rw [inner_add_right, inner_smul_right, real_inner_comm (b3 j) a, sl_inner_b3 j]
    rw [h1, h2]
  have hd_exp : HasDerivAt (fun t : ℝ => Real.exp (⟪b, x⟫_ℝ + t * b j))
      (Real.exp ⟪b, x⟫_ℝ * b j) 0 := by
    have harg : HasDerivAt (fun t : ℝ => ⟪b, x⟫_ℝ + t * b j) (b j) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (b j)).const_add ⟪b, x⟫_ℝ
    refine ((Real.hasDerivAt_exp (⟪b, x⟫_ℝ + 0 * b j)).comp (0 : ℝ) harg).congr_deriv ?_
    simp
  have hd_cos : HasDerivAt (fun t : ℝ => Real.cos (⟪a, x⟫_ℝ + t * a j))
      (-(Real.sin ⟪a, x⟫_ℝ) * a j) 0 := by
    have harg : HasDerivAt (fun t : ℝ => ⟪a, x⟫_ℝ + t * a j) (a j) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (a j)).const_add ⟪a, x⟫_ℝ
    refine ((Real.hasDerivAt_cos (⟪a, x⟫_ℝ + 0 * a j)).comp (0 : ℝ) harg).congr_deriv ?_
    simp
  have hprod : HasDerivAt
      (fun t : ℝ => Real.exp (⟪b, x⟫_ℝ + t * b j) * Real.cos (⟪a, x⟫_ℝ + t * a j))
      (Real.exp ⟪b, x⟫_ℝ * b j * Real.cos (⟪a, x⟫_ℝ + 0 * a j) +
        Real.exp (⟪b, x⟫_ℝ + 0 * b j) * (-(Real.sin ⟪a, x⟫_ℝ) * a j)) 0 :=
    hd_exp.mul hd_cos
  rw [← hfun] at hprod
  have heq := hfd.unique hprod
  unfold dirDerivR harmCosExp harmSinExp
  unfold harmCosExp at heq
  simp only [zero_smul, add_zero, zero_mul] at heq
  linarith

lemma dirDerivR_harmSinExp (a b : R3) (j : Fin 3) (x : R3) :
    dirDerivR b3 j (harmSinExp a b) x =
      b j * harmSinExp a b x + a j * harmCosExp a b x := by
  have hline : HasDerivAt (fun t : ℝ => x + t • b3 j) (b3 j) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b3 j)).const_add x
  have hfd0 : HasFDerivAt (harmSinExp a b) (fderiv ℝ (harmSinExp a b) (x + (0 : ℝ) • b3 j))
      (x + (0 : ℝ) • b3 j) := by
    simpa using ((contDiff_harmSinExp a b).differentiable (by norm_num) x).hasFDerivAt
  have hfd := hfd0.comp_hasDerivAt (0 : ℝ) hline
  have hfun : (fun t : ℝ => harmSinExp a b (x + t • b3 j)) =
      fun t => Real.exp (⟪b, x⟫_ℝ + t * b j) * Real.sin (⟪a, x⟫_ℝ + t * a j) := funext fun t => by
    unfold harmSinExp
    have h1 : ⟪b, x + t • b3 j⟫_ℝ = ⟪b, x⟫_ℝ + t * b j := by
      rw [inner_add_right, inner_smul_right, real_inner_comm (b3 j) b, sl_inner_b3 j]
    have h2 : ⟪a, x + t • b3 j⟫_ℝ = ⟪a, x⟫_ℝ + t * a j := by
      rw [inner_add_right, inner_smul_right, real_inner_comm (b3 j) a, sl_inner_b3 j]
    rw [h1, h2]
  have hd_exp : HasDerivAt (fun t : ℝ => Real.exp (⟪b, x⟫_ℝ + t * b j))
      (Real.exp ⟪b, x⟫_ℝ * b j) 0 := by
    have harg : HasDerivAt (fun t : ℝ => ⟪b, x⟫_ℝ + t * b j) (b j) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (b j)).const_add ⟪b, x⟫_ℝ
    refine ((Real.hasDerivAt_exp (⟪b, x⟫_ℝ + 0 * b j)).comp (0 : ℝ) harg).congr_deriv ?_
    simp
  have hd_sin : HasDerivAt (fun t : ℝ => Real.sin (⟪a, x⟫_ℝ + t * a j))
      (Real.cos ⟪a, x⟫_ℝ * a j) 0 := by
    have harg : HasDerivAt (fun t : ℝ => ⟪a, x⟫_ℝ + t * a j) (a j) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (a j)).const_add ⟪a, x⟫_ℝ
    refine ((Real.hasDerivAt_sin (⟪a, x⟫_ℝ + 0 * a j)).comp (0 : ℝ) harg).congr_deriv ?_
    simp
  have hprod : HasDerivAt
      (fun t : ℝ => Real.exp (⟪b, x⟫_ℝ + t * b j) * Real.sin (⟪a, x⟫_ℝ + t * a j))
      (Real.exp ⟪b, x⟫_ℝ * b j * Real.sin (⟪a, x⟫_ℝ + 0 * a j) +
        Real.exp (⟪b, x⟫_ℝ + 0 * b j) * (Real.cos ⟪a, x⟫_ℝ * a j)) 0 :=
    hd_exp.mul hd_sin
  rw [← hfun] at hprod
  have heq := hfd.unique hprod
  unfold dirDerivR harmCosExp harmSinExp
  unfold harmSinExp at heq
  simp only [zero_smul, add_zero, zero_mul] at heq
  linarith

/-- Exact harmonicity of `harmCosExp a b` and `harmSinExp a b` whenever `⟪a, b⟫ = 0` and `‖a‖ =
‖b‖`. -/
lemma laplacianR_harmCosExp_eq_zero {a b : R3} (horth : ⟪a, b⟫_ℝ = 0) (hnorm : ‖a‖ = ‖b‖) (x : R3) :
    laplacianR (harmCosExp a b) x = 0 := by
  have hd2 : ∀ j : Fin 3, dirDerivR b3 j (dirDerivR b3 j (harmCosExp a b)) x =
      (b j ^ 2 - a j ^ 2) * harmCosExp a b x - 2 * a j * b j * harmSinExp a b x := fun j => by
    have hfun : dirDerivR b3 j (harmCosExp a b) =
        fun y => b j * harmCosExp a b y - a j * harmSinExp a b y :=
          funext (dirDerivR_harmCosExp a b j)
    rw [hfun]
    unfold dirDerivR
    have hfd : HasFDerivAt (fun y => b j * harmCosExp a b y - a j * harmSinExp a b y)
        (b j • fderiv ℝ (harmCosExp a b) x - a j • fderiv ℝ (harmSinExp a b) x) x :=
      (((contDiff_harmCosExp a b).differentiable (by norm_num) x).hasFDerivAt.const_smul (b j)).sub
        (((contDiff_harmSinExp a b).differentiable (by norm_num) x).hasFDerivAt.const_smul (a j))
    rw [hfd.fderiv]
    simp only [sub_apply, smul_apply, smul_eq_mul]
    have h1 : fderiv ℝ (harmCosExp a b) x (b3 j) = dirDerivR b3 j (harmCosExp a b) x := rfl
    have h2 : fderiv ℝ (harmSinExp a b) x (b3 j) = dirDerivR b3 j (harmSinExp a b) x := rfl
    rw [h1, h2, dirDerivR_harmCosExp, dirDerivR_harmSinExp]; ring
  unfold laplacianR
  simp_rw [hd2]
  have hsum_sq : ∑ j : Fin 3, (b j ^ 2 - a j ^ 2) = ‖b‖ ^ 2 - ‖a‖ ^ 2 := by
    rw [Finset.sum_sub_distrib, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  have hsum_ab : ∑ j : Fin 3, a j * b j = ⟪a, b⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]; simp [mul_comm]
  have hrearr : ∑ j : Fin 3, ((b j ^ 2 - a j ^ 2) * harmCosExp a b x -
      2 * a j * b j * harmSinExp a b x) =
      (∑ j : Fin 3, (b j ^ 2 - a j ^ 2)) * harmCosExp a b x -
        2 * (∑ j : Fin 3, a j * b j) * harmSinExp a b x := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
    congr 1
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hrearr, hsum_sq, hsum_ab, hnorm, horth]; ring

lemma laplacianR_harmSinExp_eq_zero {a b : R3} (horth : ⟪a, b⟫_ℝ = 0) (hnorm : ‖a‖ = ‖b‖) (x : R3) :
    laplacianR (harmSinExp a b) x = 0 := by
  have hd2 : ∀ j : Fin 3, dirDerivR b3 j (dirDerivR b3 j (harmSinExp a b)) x =
      (b j ^ 2 - a j ^ 2) * harmSinExp a b x + 2 * a j * b j * harmCosExp a b x := fun j => by
    have hfun : dirDerivR b3 j (harmSinExp a b) =
        fun y => b j * harmSinExp a b y + a j * harmCosExp a b y :=
          funext (dirDerivR_harmSinExp a b j)
    rw [hfun]
    unfold dirDerivR
    have hfd : HasFDerivAt (fun y => b j * harmSinExp a b y + a j * harmCosExp a b y)
        (b j • fderiv ℝ (harmSinExp a b) x + a j • fderiv ℝ (harmCosExp a b) x) x :=
      (((contDiff_harmSinExp a b).differentiable (by norm_num) x).hasFDerivAt.const_smul (b j)).add
        (((contDiff_harmCosExp a b).differentiable (by norm_num) x).hasFDerivAt.const_smul (a j))
    rw [hfd.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    have h1 : fderiv ℝ (harmCosExp a b) x (b3 j) = dirDerivR b3 j (harmCosExp a b) x := rfl
    have h2 : fderiv ℝ (harmSinExp a b) x (b3 j) = dirDerivR b3 j (harmSinExp a b) x := rfl
    rw [h1, h2, dirDerivR_harmCosExp, dirDerivR_harmSinExp]; ring
  unfold laplacianR
  simp_rw [hd2]
  have hsum_sq : ∑ j : Fin 3, (b j ^ 2 - a j ^ 2) = ‖b‖ ^ 2 - ‖a‖ ^ 2 := by
    rw [Finset.sum_sub_distrib, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  have hsum_ab : ∑ j : Fin 3, a j * b j = ⟪a, b⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]; simp [mul_comm]
  have hrearr : ∑ j : Fin 3, ((b j ^ 2 - a j ^ 2) * harmSinExp a b x +
      2 * a j * b j * harmCosExp a b x) =
      (∑ j : Fin 3, (b j ^ 2 - a j ^ 2)) * harmSinExp a b x +
        2 * (∑ j : Fin 3, a j * b j) * harmCosExp a b x := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    congr 1
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hrearr, hsum_sq, hsum_ab, hnorm, horth]; ring

/-- Elementary 3D orthogonal vector of equal norm: for every `a : R3`, there exists `b : R3`
with `⟪a, b⟫_ℝ = 0` and `‖b‖ = ‖a‖`! -/
lemma exists_ortho_same_norm_R3 (a : R3) : ∃ b : R3, ⟪a, b⟫_ℝ = 0 ∧ ‖b‖ = ‖a‖ := by
  by_cases ha : a = 0
  · subst ha; exact ⟨0, by simp, rfl⟩
  -- Pick `v` orthogonal to `a` and nonzero (at least one of `(-a 1, a 0, 0)` or `(0, -a 2, a 1)` is
  -- nonzero):
  have hv_ex : ∃ v : R3, ⟪a, v⟫_ℝ = 0 ∧ v ≠ 0 := by
    by_cases h01 : a 0 = 0 ∧ a 1 = 0
    · refine ⟨WithLp.toLp 2 ![1, 0, 0], ?_, fun h => ?_⟩
      · rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
        simp [h01.1, h01.2]
      · have h0 := congrArg (fun w : R3 => w 0) h; simp at h0
    · refine ⟨WithLp.toLp 2 ![-(a 1), a 0, 0], ?_, fun h => ?_⟩
      · rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
        simp; ring
      · apply h01
        have h0 : -(a 1) = 0 := by simpa using congrArg (fun w : R3 => w 0) h
        have h1 : a 0 = 0 := by simpa using congrArg (fun w : R3 => w 1) h
        exact ⟨h1, neg_eq_zero.mp h0⟩
  obtain ⟨v, hv_orth, hv_ne⟩ := hv_ex
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  refine ⟨(‖a‖ / ‖v‖) • v, ?_, ?_⟩
  · rw [inner_smul_right, hv_orth, mul_zero]
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg a) hv_pos.le),
      div_mul_cancel₀ _ hv_pos.ne']

/-- **Exact Harmonic-Product Fourier Bound for the 3D Semilinear Calderón Problem (`m ≥ 2`):**
Recovers the exact 3D box Fourier transform `‖∫_{Q_L} (q₁ - q₂)(x) exp(-i ⟪ξ, x⟫) dx‖` with ZERO
CGO remainders directly from `weakSemilinearDtN`! -/
theorem semilinear_calderon_fourier_bound_3D
    {L M_q ε δ : ℝ} (hL : 0 < L) (hMq : 0 ≤ M_q) (hε : 0 < ε) (hδ : 0 ≤ δ)
    {m : ℕ} (hm : 2 ≤ m)
    {q₁ q₂ : R3 → ℝ} (hq₁_c : Continuous q₁) (hq₂_c : Continuous q₂)
    (hq₁_b : ∀ x ∈ closedBox3 L, |q₁ x| ≤ M_q) (hq₂_b : ∀ x ∈ closedBox3 L, |q₂ x| ≤ M_q)
    (ξ : R3)
    (hsmall_eps : ε * (m : ℝ) * Real.exp (L * ‖ξ‖) ≤ semilinearRadius L M_q m)
    (hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
        (hsm : ‖weakHarmLiftCB hL g hg‖ ≤ semilinearRadius L M_q m),
      |weakSemilinearDtN hL hMq hm hq₁_c hq₁_b hg hsm (embH1 L hL h (hh.of_le (by norm_num))) -
        weakSemilinearDtN hL hMq hm hq₂_c hq₂_b hg hsm (embH1 L hL h (hh.of_le (by norm_num)))| ≤
        δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖) :
    let B := Real.exp (L * ‖ξ‖)
    let H := Real.sqrt (L ^ 3) * (1 + ‖ξ‖) * B
    ‖∫ x in boxSetND b3 L, ((q₁ x - q₂ x : ℝ) : ℂ) * Complex.exp (-Complex.I * (⟪ξ, x⟫_ℝ : ℂ))‖ ≤
      4 * (((2 : ℝ) ^ m / ((m.factorial : ℝ) * ε ^ m)) * (δ * H) +
        ((2 : ℝ) ^ m / (m.factorial : ℝ)) *
          (2 * L ^ 3 * M_q * B * (m : ℝ) * dirGreenSupConst L * M_q *
            (2 * (m : ℝ) * B) ^ (2 * m - 1)) * ε ^ (m - 1)) := by
  intro B H
  -- Let `a = -(1/2) • ξ` and choose `b` orthogonal to `a` with `‖b‖ = ‖a‖ = ‖ξ‖ / 2`:
  set a : R3 := (-1 / 2 : ℝ) • ξ
  obtain ⟨b, hab_orth, hab_norm⟩ := exists_ortho_same_norm_R3 a
  have ha_norm : ‖a‖ = ‖ξ‖ / 2 := by
    dsimp only [a]; rw [norm_smul, Real.norm_eq_abs]; norm_num; ring
  have hb_norm : ‖b‖ = ‖ξ‖ / 2 := hab_norm.trans ha_norm
  have hneg_orth : ⟪a, -b⟫_ℝ = 0 := by rw [inner_neg_right, hab_orth, neg_zero]
  have hneg_norm : ‖a‖ = ‖-b‖ := by rw [norm_neg, ← hab_norm]
  -- Pointwise bound `|harmCosExp a (±b) x|, |harmSinExp a (±b) x| ≤ B = exp(L * ‖ξ‖)` on
  -- `closedBox3 L`:
  have hbox_norm : ∀ x ∈ closedBox3 L, ‖x‖ ≤ L := fun x hx => by
    have hsq : ‖x‖ ^ 2 ≤ 3 * (L / 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      have hc : ∀ j : Fin 3, ‖x j‖ ^ 2 ≤ (L / 2) ^ 2 := fun j => by
        rw [Real.norm_eq_abs, sq_abs]
        have hj := sl_mem_closedBox3_coord hx j
        have habs : |x j| ≤ L / 2 := abs_le.mpr ⟨by linarith [hj.1], hj.2⟩
        nlinarith [sq_abs (x j)]
      linarith [hc 0, hc 1, hc 2]
    nlinarith [norm_nonneg x]
  have hexp_bd : ∀ (v : R3), ‖v‖ = ‖ξ‖ / 2 → ∀ x ∈ closedBox3 L, Real.exp ⟪v, x⟫_ℝ ≤ B := by
    intro v hv x hx
    dsimp only [B]
    refine Real.exp_le_exp.mpr ?_
    have hcs := real_inner_le_norm v x
    have hxL := hbox_norm x hx
    nlinarith [norm_nonneg ξ]
  have hcos_b : ∀ (v : R3), ‖v‖ = ‖ξ‖ / 2 → ∀ x ∈ closedBox3 L, |harmCosExp a v x| ≤ B := by
    intro v hv x hx
    unfold harmCosExp; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp ⟪v, x⟫_ℝ * |Real.cos ⟪a, x⟫_ℝ|
        ≤ Real.exp ⟪v, x⟫_ℝ * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le
      _ = Real.exp ⟪v, x⟫_ℝ := mul_one _
      _ ≤ B := hexp_bd v hv x hx
  have hsin_b : ∀ (v : R3), ‖v‖ = ‖ξ‖ / 2 → ∀ x ∈ closedBox3 L, |harmSinExp a v x| ≤ B := by
    intro v hv x hx
    unfold harmSinExp; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp ⟪v, x⟫_ℝ * |Real.sin ⟪a, x⟫_ℝ|
        ≤ Real.exp ⟪v, x⟫_ℝ * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (Real.exp_pos _).le
      _ = Real.exp ⟪v, x⟫_ℝ := mul_one _
      _ ≤ B := hexp_bd v hv x hx
  have h1_le_B : (1 : ℝ) ≤ B := by
    dsimp only [B]; exact Real.one_le_exp (mul_nonneg hL.le (norm_nonneg ξ))
  -- `H¹(Q_L)` norm bound `‖embH1 (harmCosExp a b)‖ ≤ H` and `‖embH1 (harmSinExp a b)‖ ≤ H`:
  have hH1_bd : ∀ (f₀ : R3 → ℝ) (hf₀ : ContDiff ℝ 2 f₀),
      (∀ x ∈ closedBox3 L, |f₀ x| ≤ B) →
      (∀ x ∈ closedBox3 L, ∑ j : Fin 3, (gradVec f₀ x j) ^ 2 ≤ ‖ξ‖ ^ 2 * B ^ 2) →
      ‖embH1 L hL f₀ (hf₀.of_le (by norm_num))‖ ≤ H := by
    intro f₀ hf₀ hfb hgb
    have hsq : ‖embH1 L hL f₀ (hf₀.of_le (by norm_num))‖ ^ 2 ≤ H ^ 2 := by
      rw [h1_norm_sq_eq L _, h1ValNormSq_embH1 hL (hf₀.of_le (by norm_num)),
        h1GradNormSq_embH1 hL (hf₀.of_le (by norm_num))]
      have hval_le : ∫ x in boxSetND b3 L, f₀ x ^ 2 ≤ L ^ 3 * B ^ 2 := by
        have hle := setIntegral_mono_on
          (integrableOn_boxSetND_of_continuousR b3 L (f := fun x => f₀ x ^ 2)
            (hf₀.continuous.pow 2))
          (integrableOn_boxSetND_of_continuousR b3 L continuous_const)
          (measurableSet_boxSetND b3 L)
          (fun x hx => by
            have h := hfb x (boxSetND_subset_closedBox3 L hx)
            have hs := pow_le_pow_left₀ (abs_nonneg _) h 2; rwa [sq_abs] at hs)
        have hvol : ∫ _x in boxSetND b3 L, B ^ 2 = L ^ 3 * B ^ 2 := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, volume_boxSetND b3 hL,
            ENNReal.toReal_ofReal (by positivity)]
        linarith
      have hgrad_le : ∫ x in boxSetND b3 L, ∑ j : Fin 3, (gradVec f₀ x j) ^ 2 ≤
          L ^ 3 * (‖ξ‖ ^ 2 * B ^ 2) := by
        have hcg : Continuous (fun x : R3 => ∑ j : Fin 3, (gradVec f₀ x j) ^ 2) :=
          sl_cont_finset_sum Finset.univ fun j _ =>
            (continuous_gradVec_coord_h1 (hf₀.of_le (by norm_num)) j).pow 2
        have hle := setIntegral_mono_on
          (integrableOn_boxSetND_of_continuousR b3 L hcg)
          (integrableOn_boxSetND_of_continuousR b3 L continuous_const)
          (measurableSet_boxSetND b3 L)
          (fun x hx => hgb x (boxSetND_subset_closedBox3 L hx))
        have hvol : ∫ _x in boxSetND b3 L, ‖ξ‖ ^ 2 * B ^ 2 = L ^ 3 * (‖ξ‖ ^ 2 * B ^ 2) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, volume_boxSetND b3 hL,
            ENNReal.toReal_ofReal (by positivity)]
        linarith
      dsimp only [H]
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      have h1ξ : 1 + ‖ξ‖ ^ 2 ≤ (1 + ‖ξ‖) ^ 2 := by nlinarith [norm_nonneg ξ]
      have hmul := mul_le_mul_of_nonneg_left h1ξ (mul_nonneg (pow_pos hL 3).le (sq_nonneg B))
      linarith
    have hH_nn : 0 ≤ H := by dsimp only [H, B]; positivity
    calc ‖embH1 L hL f₀ (hf₀.of_le (by norm_num))‖
        = Real.sqrt (‖embH1 L hL f₀ (hf₀.of_le (by norm_num))‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (H ^ 2) := Real.sqrt_le_sqrt hsq
      _ = H := Real.sqrt_sq hH_nn
  have hgrad_cos : ∀ x ∈ closedBox3 L,
      ∑ j : Fin 3, (gradVec (harmCosExp a b) x j) ^ 2 ≤ ‖ξ‖ ^ 2 * B ^ 2 := fun x hx => by
    have hpt : ∀ j : Fin 3, gradVec (harmCosExp a b) x j =
        b j * harmCosExp a b x - a j * harmSinExp a b x := fun j => by
      have h1 : gradVec (harmCosExp a b) x j = dirDerivR b3 j (harmCosExp a b) x := by
        simp [gradVec, dirDerivR, b3, EuclideanSpace.basisFun_apply]
      rw [h1, dirDerivR_harmCosExp]
    simp_rw [hpt]
    have hsq_j : ∀ j : Fin 3, (b j * harmCosExp a b x - a j * harmSinExp a b x) ^ 2 ≤
        2 * (b j ^ 2 + a j ^ 2) * B ^ 2 := fun j => by
      have h1 : (b j * harmCosExp a b x - a j * harmSinExp a b x) ^ 2 ≤
          2 * ((b j * harmCosExp a b x) ^ 2 + (a j * harmSinExp a b x) ^ 2) := by
        nlinarith [sq_nonneg (b j * harmCosExp a b x + a j * harmSinExp a b x)]
      have hc2 : (harmCosExp a b x) ^ 2 ≤ B ^ 2 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) (hcos_b b hb_norm x hx) 2; rwa [sq_abs] at h
      have hs2 : (harmSinExp a b x) ^ 2 ≤ B ^ 2 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) (hsin_b b hb_norm x hx) 2; rwa [sq_abs] at h
      have h2 : (b j * harmCosExp a b x) ^ 2 ≤ b j ^ 2 * B ^ 2 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_left hc2 (sq_nonneg _)
      have h3 : (a j * harmSinExp a b x) ^ 2 ≤ a j ^ 2 * B ^ 2 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_left hs2 (sq_nonneg _)
      linarith
    calc ∑ j : Fin 3, (b j * harmCosExp a b x - a j * harmSinExp a b x) ^ 2
        ≤ ∑ j : Fin 3, (2 * (b j ^ 2 + a j ^ 2) * B ^ 2) := Finset.sum_le_sum fun j _ => hsq_j j
      _ = 2 * ((∑ j : Fin 3, b j ^ 2) + (∑ j : Fin 3, a j ^ 2)) * B ^ 2 := by
          rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib]
      _ = 2 * (‖b‖ ^ 2 + ‖a‖ ^ 2) * B ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq b, EuclideanSpace.norm_sq_eq a]
          simp [Real.norm_eq_abs, sq_abs]
      _ = ‖ξ‖ ^ 2 * B ^ 2 := by rw [hb_norm, ha_norm]; ring
  have hgrad_sin : ∀ x ∈ closedBox3 L,
      ∑ j : Fin 3, (gradVec (harmSinExp a b) x j) ^ 2 ≤ ‖ξ‖ ^ 2 * B ^ 2 := fun x hx => by
    have hpt : ∀ j : Fin 3, gradVec (harmSinExp a b) x j =
        b j * harmSinExp a b x + a j * harmCosExp a b x := fun j => by
      have h1 : gradVec (harmSinExp a b) x j = dirDerivR b3 j (harmSinExp a b) x := by
        simp [gradVec, dirDerivR, b3, EuclideanSpace.basisFun_apply]
      rw [h1, dirDerivR_harmSinExp]
    simp_rw [hpt]
    have hsq_j : ∀ j : Fin 3, (b j * harmSinExp a b x + a j * harmCosExp a b x) ^ 2 ≤
        2 * (b j ^ 2 + a j ^ 2) * B ^ 2 := fun j => by
      have h1 : (b j * harmSinExp a b x + a j * harmCosExp a b x) ^ 2 ≤
          2 * ((b j * harmSinExp a b x) ^ 2 + (a j * harmCosExp a b x) ^ 2) := by
        nlinarith [sq_nonneg (b j * harmSinExp a b x - a j * harmCosExp a b x)]
      have hc2 : (harmCosExp a b x) ^ 2 ≤ B ^ 2 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) (hcos_b b hb_norm x hx) 2; rwa [sq_abs] at h
      have hs2 : (harmSinExp a b x) ^ 2 ≤ B ^ 2 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) (hsin_b b hb_norm x hx) 2; rwa [sq_abs] at h
      have h2 : (b j * harmSinExp a b x) ^ 2 ≤ b j ^ 2 * B ^ 2 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_left hs2 (sq_nonneg _)
      have h3 : (a j * harmCosExp a b x) ^ 2 ≤ a j ^ 2 * B ^ 2 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_left hc2 (sq_nonneg _)
      linarith
    calc ∑ j : Fin 3, (b j * harmSinExp a b x + a j * harmCosExp a b x) ^ 2
        ≤ ∑ j : Fin 3, (2 * (b j ^ 2 + a j ^ 2) * B ^ 2) := Finset.sum_le_sum fun j _ => hsq_j j
      _ = 2 * ((∑ j : Fin 3, b j ^ 2) + (∑ j : Fin 3, a j ^ 2)) * B ^ 2 := by
          rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib]
      _ = 2 * (‖b‖ ^ 2 + ‖a‖ ^ 2) * B ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq b, EuclideanSpace.norm_sq_eq a]
          simp [Real.norm_eq_abs, sq_abs]
      _ = ‖ξ‖ ^ 2 * B ^ 2 := by rw [hb_norm, ha_norm]; ring
  -- Helper applying `semilinear_higher_order_linearization_bound` to any pair `(f₀, g₁)` padded
  -- with `1`:
  set Bound := ((2 : ℝ) ^ m / ((m.factorial : ℝ) * ε ^ m)) * (δ * H) +
      ((2 : ℝ) ^ m / (m.factorial : ℝ)) *
        (2 * L ^ 3 * M_q * B * (m : ℝ) * dirGreenSupConst L * M_q *
          (2 * (m : ℝ) * B) ^ (2 * m - 1)) * ε ^ (m - 1)
  have hpair : ∀ (f₀ g₁ : R3 → ℝ) (hf₀ : ContDiff ℝ 2 f₀) (hg₁ : ContDiff ℝ 2 g₁),
      (∀ x ∈ closedBox3 L, laplacianR f₀ x = 0) →
      (∀ x ∈ closedBox3 L, laplacianR g₁ x = 0) →
      (∀ x ∈ closedBox3 L, |f₀ x| ≤ B) →
      (∀ x ∈ closedBox3 L, |g₁ x| ≤ B) →
      ‖embH1 L hL f₀ (hf₀.of_le (by norm_num))‖ ≤ H →
      |∫ x in boxSetND b3 L, (q₁ x - q₂ x) * f₀ x * g₁ x| ≤ Bound := by
    intro f₀ g₁ hf₀ hg₁ hf₀_h hg₁_h hf₀_b hg₁_b hf₀_H
    let j0 : Fin m := ⟨0, by omega⟩
    let f : Fin m → R3 → ℝ := fun j => if j = j0 then g₁ else fun _ => 1
    have hprod_eq : ∀ x : R3, ∏ j : Fin m, f j x = g₁ x := fun x => by
      rw [Finset.prod_eq_single j0]
      · simp [f]
      · intro j _ hj; simp [f, hj]
      · intro h; exact absurd (Finset.mem_univ j0) h
    have hf_cd : ∀ j : Fin m, ContDiff ℝ 2 (f j) := fun j => by
      dsimp only [f]; split_ifs
      · exact hg₁
      · exact contDiff_const
    have hf_harm : ∀ j : Fin m, ∀ x ∈ closedBox3 L, laplacianR (f j) x = 0 := fun j x hx => by
      dsimp only [f]; split_ifs
      · exact hg₁_h x hx
      · unfold laplacianR dirDerivR; simp
    have hf_b : ∀ j : Fin m, ∀ x ∈ closedBox3 L, |f j x| ≤ B := fun j x hx => by
      dsimp only [f]; split_ifs
      · exact hg₁_b x hx
      · simpa using h1_le_B
    have hlin := semilinear_higher_order_linearization_bound hL hMq (Real.exp_pos _).le hε
      (mul_nonneg hδ (by dsimp only [H, B]; positivity)) hm hq₁_c hq₂_c hq₁_b hq₂_b
      hf₀ hf₀_h hf₀_b hf_cd hf_harm hf_b hsmall_eps
      (fun S => (hDtN _ f₀ _ hf₀ _).trans (mul_le_mul_of_nonneg_left hf₀_H hδ))
    simpa [hprod_eq, Bound] using hlin
  -- Apply `hpair` to the 4 harmonic pairs `(cos, cos), (sin, sin), (cos, sin), (sin, cos)`:
  have hcc := hpair (harmCosExp a b) (harmCosExp a (-b))
    (contDiff_harmCosExp a b) (contDiff_harmCosExp a (-b))
    (fun x _ => laplacianR_harmCosExp_eq_zero hab_orth hab_norm.symm x)
    (fun x _ => laplacianR_harmCosExp_eq_zero hneg_orth hneg_norm x)
    (hcos_b b hb_norm) (hcos_b (-b) (by rw [norm_neg]; exact hb_norm))
    (hH1_bd _ (contDiff_harmCosExp a b) (hcos_b b hb_norm) hgrad_cos)
  have hss := hpair (harmSinExp a b) (harmSinExp a (-b))
    (contDiff_harmSinExp a b) (contDiff_harmSinExp a (-b))
    (fun x _ => laplacianR_harmSinExp_eq_zero hab_orth hab_norm.symm x)
    (fun x _ => laplacianR_harmSinExp_eq_zero hneg_orth hneg_norm x)
    (hsin_b b hb_norm) (hsin_b (-b) (by rw [norm_neg]; exact hb_norm))
    (hH1_bd _ (contDiff_harmSinExp a b) (hsin_b b hb_norm) hgrad_sin)
  have hcs := hpair (harmCosExp a b) (harmSinExp a (-b))
    (contDiff_harmCosExp a b) (contDiff_harmSinExp a (-b))
    (fun x _ => laplacianR_harmCosExp_eq_zero hab_orth hab_norm.symm x)
    (fun x _ => laplacianR_harmSinExp_eq_zero hneg_orth hneg_norm x)
    (hcos_b b hb_norm) (hsin_b (-b) (by rw [norm_neg]; exact hb_norm))
    (hH1_bd _ (contDiff_harmCosExp a b) (hcos_b b hb_norm) hgrad_cos)
  have hsc := hpair (harmSinExp a b) (harmCosExp a (-b))
    (contDiff_harmSinExp a b) (contDiff_harmCosExp a (-b))
    (fun x _ => laplacianR_harmSinExp_eq_zero hab_orth hab_norm.symm x)
    (fun x _ => laplacianR_harmCosExp_eq_zero hneg_orth hneg_norm x)
    (hsin_b b hb_norm) (hcos_b (-b) (by rw [norm_neg]; exact hb_norm))
    (hH1_bd _ (contDiff_harmSinExp a b) (hsin_b b hb_norm) hgrad_sin)
  -- Exact trigonometric identities:
  -- `cos(⟪ξ, x⟫) = harmCosExp a b x * harmCosExp a (-b) x - harmSinExp a b x * harmSinExp a (-b) x`
  -- `-sin(⟪ξ, x⟫) = harmCosExp a b x * harmSinExp a (-b) x + harmSinExp a b x * harmCosExp a (-b)
  -- x`!
  have htrig_cos : ∀ x : R3, Real.cos ⟪ξ, x⟫_ℝ =
      harmCosExp a b x * harmCosExp a (-b) x - harmSinExp a b x * harmSinExp a (-b) x := fun x => by
    unfold harmCosExp harmSinExp
    have hexp1 : Real.exp ⟪b, x⟫_ℝ * Real.exp ⟪-b, x⟫_ℝ = 1 := by
      rw [← Real.exp_add, inner_neg_left, add_neg_cancel, Real.exp_zero]
    have h2a : 2 * ⟪a, x⟫_ℝ = -⟪ξ, x⟫_ℝ := by
      dsimp only [a]; rw [inner_smul_left]; simp; ring
    calc Real.cos ⟪ξ, x⟫_ℝ = Real.cos (-⟪ξ, x⟫_ℝ) := (Real.cos_neg _).symm
      _ = Real.cos (2 * ⟪a, x⟫_ℝ) := by rw [h2a]
      _ = Real.cos (⟪a, x⟫_ℝ + ⟪a, x⟫_ℝ) := by rw [two_mul]
      _ = Real.cos ⟪a, x⟫_ℝ * Real.cos ⟪a, x⟫_ℝ - Real.sin ⟪a, x⟫_ℝ * Real.sin ⟪a, x⟫_ℝ :=
          Real.cos_add _ _
      _ = (Real.exp ⟪b, x⟫_ℝ * Real.exp ⟪-b, x⟫_ℝ) *
            (Real.cos ⟪a, x⟫_ℝ * Real.cos ⟪a, x⟫_ℝ - Real.sin ⟪a, x⟫_ℝ * Real.sin ⟪a, x⟫_ℝ) := by
          rw [hexp1, one_mul]
      _ = _ := by ring
  have htrig_sin : ∀ x : R3, -Real.sin ⟪ξ, x⟫_ℝ =
      harmCosExp a b x * harmSinExp a (-b) x + harmSinExp a b x * harmCosExp a (-b) x := fun x => by
    unfold harmCosExp harmSinExp
    have hexp1 : Real.exp ⟪b, x⟫_ℝ * Real.exp ⟪-b, x⟫_ℝ = 1 := by
      rw [← Real.exp_add, inner_neg_left, add_neg_cancel, Real.exp_zero]
    have h2a : 2 * ⟪a, x⟫_ℝ = -⟪ξ, x⟫_ℝ := by
      dsimp only [a]; rw [inner_smul_left]; simp; ring
    calc -Real.sin ⟪ξ, x⟫_ℝ = Real.sin (-⟪ξ, x⟫_ℝ) := (Real.sin_neg _).symm
      _ = Real.sin (2 * ⟪a, x⟫_ℝ) := by rw [h2a]
      _ = Real.sin (⟪a, x⟫_ℝ + ⟪a, x⟫_ℝ) := by rw [two_mul]
      _ = Real.sin ⟪a, x⟫_ℝ * Real.cos ⟪a, x⟫_ℝ + Real.cos ⟪a, x⟫_ℝ * Real.sin ⟪a, x⟫_ℝ :=
          Real.sin_add _ _
      _ = (Real.exp ⟪b, x⟫_ℝ * Real.exp ⟪-b, x⟫_ℝ) *
            (Real.sin ⟪a, x⟫_ℝ * Real.cos ⟪a, x⟫_ℝ + Real.cos ⟪a, x⟫_ℝ * Real.sin ⟪a, x⟫_ℝ) := by
          rw [hexp1, one_mul]
      _ = _ := by ring
  -- Split `∫ (q₁ - q₂) exp(-i ⟪ξ, x⟫)` into real and imaginary parts:
  set I_re := ∫ x in boxSetND b3 L, (q₁ x - q₂ x) * Real.cos ⟪ξ, x⟫_ℝ
  set I_im := ∫ x in boxSetND b3 L, (q₁ x - q₂ x) * (-Real.sin ⟪ξ, x⟫_ℝ)
  have hC_eq : ∫ x in boxSetND b3 L,
      ((q₁ x - q₂ x : ℝ) : ℂ) * Complex.exp (-Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) =
      (I_re : ℂ) + (I_im : ℂ) * Complex.I := by
    have hpt : ∀ x : R3,
        ((q₁ x - q₂ x : ℝ) : ℂ) * Complex.exp (-Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) =
          (((q₁ x - q₂ x) * Real.cos ⟪ξ, x⟫_ℝ : ℝ) : ℂ) +
          (((q₁ x - q₂ x) * (-Real.sin ⟪ξ, x⟫_ℝ) : ℝ) : ℂ) * Complex.I := fun x => by
      have harg : -Complex.I * (⟪ξ, x⟫_ℝ : ℂ) = ((-⟪ξ, x⟫_ℝ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]
      push_cast; ring
    simp_rw [hpt]
    have hc1 : Continuous (fun x : R3 => (((q₁ x - q₂ x) * Real.cos ⟪ξ, x⟫_ℝ : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        ((hq₁_c.sub hq₂_c).mul (Real.continuous_cos.comp (innerSL ℝ ξ).continuous))
    have hc2 : Continuous (fun x : R3 =>
      (((q₁ x - q₂ x) * (-Real.sin ⟪ξ, x⟫_ℝ) : ℝ) : ℂ) * Complex.I) :=
      (Complex.continuous_ofReal.comp
        ((hq₁_c.sub hq₂_c).mul (Real.continuous_sin.comp (innerSL ℝ ξ).continuous).neg)).mul
        continuous_const
    rw [integral_add (integrableOn_boxSetND_of_continuousC b3 L hc1)
      (integrableOn_boxSetND_of_continuousC b3 L hc2), integral_mul_const]
    have hre_c : ∫ x in boxSetND b3 L, (((q₁ x - q₂ x) * Real.cos ⟪ξ, x⟫_ℝ : ℝ) : ℂ) =
        (I_re : ℂ) := integral_ofReal
    have him_c : ∫ x in boxSetND b3 L, (((q₁ x - q₂ x) * (-Real.sin ⟪ξ, x⟫_ℝ) : ℝ) : ℂ) =
        (I_im : ℂ) := integral_ofReal
    rw [hre_c, him_c]
  have hIre_bd : |I_re| ≤ 2 * Bound := by
    have heq : I_re =
        (∫ x in boxSetND b3 L, (q₁ x - q₂ x) * harmCosExp a b x * harmCosExp a (-b) x) -
        (∫ x in boxSetND b3 L, (q₁ x - q₂ x) * harmSinExp a b x * harmSinExp a (-b) x) := by
      rw [← integral_sub
        (integrableOn_boxSetND_of_continuousR b3 L
          (f := fun x => (q₁ x - q₂ x) * harmCosExp a b x * harmCosExp a (-b) x)
          (((hq₁_c.sub hq₂_c).mul (contDiff_harmCosExp a b).continuous).mul
            (contDiff_harmCosExp a (-b)).continuous))
        (integrableOn_boxSetND_of_continuousR b3 L
          (f := fun x => (q₁ x - q₂ x) * harmSinExp a b x * harmSinExp a (-b) x)
          (((hq₁_c.sub hq₂_c).mul (contDiff_harmSinExp a b).continuous).mul
            (contDiff_harmSinExp a (-b)).continuous))]
      refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by
        rw [htrig_cos x]; ring
    rw [heq]
    exact (abs_sub _ _).trans (by linarith [hcc, hss])
  have hIim_bd : |I_im| ≤ 2 * Bound := by
    have heq : I_im =
        (∫ x in boxSetND b3 L, (q₁ x - q₂ x) * harmCosExp a b x * harmSinExp a (-b) x) +
        (∫ x in boxSetND b3 L, (q₁ x - q₂ x) * harmSinExp a b x * harmCosExp a (-b) x) := by
      rw [← integral_add
        (integrableOn_boxSetND_of_continuousR b3 L
          (f := fun x => (q₁ x - q₂ x) * harmCosExp a b x * harmSinExp a (-b) x)
          (((hq₁_c.sub hq₂_c).mul (contDiff_harmCosExp a b).continuous).mul
            (contDiff_harmSinExp a (-b)).continuous))
        (integrableOn_boxSetND_of_continuousR b3 L
          (f := fun x => (q₁ x - q₂ x) * harmSinExp a b x * harmCosExp a (-b) x)
          (((hq₁_c.sub hq₂_c).mul (contDiff_harmSinExp a b).continuous).mul
            (contDiff_harmCosExp a (-b)).continuous))]
      refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by
        rw [htrig_sin x]; ring
    rw [heq]
    exact (abs_add_le _ _).trans (by linarith [hcs, hsc])
  rw [hC_eq]
  calc ‖(I_re : ℂ) + (I_im : ℂ) * Complex.I‖
      ≤ ‖(I_re : ℂ)‖ + ‖(I_im : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |I_re| + |I_im| := by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ 2 * Bound + 2 * Bound := add_le_add hIre_bd hIim_bd
    _ = 4 * Bound := by ring

/-- **HEADLINE THEOREM 1 (Global Uniqueness for the Realizable Weak `H¹ ∩ C` 3D Semilinear
Elliptic Calderón Problem, ALL `m ≥ 2`):**
If two continuous signed potentials `q₁, q₂ ∈ C(closedBox3 L)` (with ZERO positivity, ZERO
smallness, and ZERO `C²` regularity assumptions!) have equal nonlinear weak `H¹` DtN pairings
`weakSemilinearDtN(q₁) = weakSemilinearDtN(q₂)` for all small `C²` traces `g` and `C²` tests `h`,
then **`q₁ x = q₂ x` for EVERY `x ∈ closedBox3 L`**! -/
theorem semilinear_calderon_uniqueness_3D
    {L M_q : ℝ} (hL : 0 < L) (hMq : 0 ≤ M_q) {m : ℕ} (hm : 2 ≤ m)
    {q₁ q₂ : R3 → ℝ} (hq₁_c : Continuous q₁) (hq₂_c : Continuous q₂)
    (hq₁_b : ∀ x ∈ closedBox3 L, |q₁ x| ≤ M_q) (hq₂_b : ∀ x ∈ closedBox3 L, |q₂ x| ≤ M_q)
    (hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
        (hsm : ‖weakHarmLiftCB hL g hg‖ ≤ semilinearRadius L M_q m),
      weakSemilinearDtN hL hMq hm hq₁_c hq₁_b hg hsm (embH1 L hL h (hh.of_le (by norm_num))) =
        weakSemilinearDtN hL hMq hm hq₂_c hq₂_b hg hsm (embH1 L hL h (hh.of_le (by norm_num)))) :
    ∀ x ∈ closedBox3 L, q₁ x = q₂ x := by
  -- Show `∫_{Q_L} (q₁ - q₂)(x) exp(-i ⟪ξ, x⟫) dx = 0` for every `ξ ∈ R3`, then apply
  -- `eq_zero_on_closedBox3_of_boxFourier_eq_zero`:
  have hfour0 : ∀ ξ : R3,
      ∫ x in boxSetND b3 L, ((q₁ x - q₂ x : ℝ) : ℂ) * Complex.exp (-Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) =
        0 := by
    intro ξ
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    by_contra hpos
    push Not at hpos
    set B := Real.exp (L * ‖ξ‖)
    set C0 : ℝ := 4 * ((2 : ℝ) ^ m / (m.factorial : ℝ)) *
      (2 * L ^ 3 * M_q * B * (m : ℝ) * dirGreenSupConst L * M_q *
        (2 * (m : ℝ) * B) ^ (2 * m - 1))
    have hC0_nn : 0 ≤ C0 := by
      dsimp only [C0, B]
      have hG := dirGreenSupConst_nonneg L
      have hm_fac : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
      positivity
    set normVal := ‖∫ x in boxSetND b3 L,
      ((q₁ x - q₂ x : ℝ) : ℂ) * Complex.exp (-Complex.I * (⟪ξ, x⟫_ℝ : ℂ))‖
    set ε := min (semilinearRadius L M_q m / ((m : ℝ) * B)) (min 1 (normVal / (2 * (C0 + 1))))
    have hmB_pos : 0 < (m : ℝ) * B := by
      dsimp only [B]
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      positivity
    have hε_pos : 0 < ε := lt_min (div_pos (semilinearRadius_pos hMq m) hmB_pos)
      (lt_min zero_lt_one (div_pos hpos (by linarith)))
    have hε_small : ε * (m : ℝ) * B ≤ semilinearRadius L M_q m := by
      calc ε * (m : ℝ) * B
          = ε * ((m : ℝ) * B) := by ring
        _ ≤ (semilinearRadius L M_q m / ((m : ℝ) * B)) * ((m : ℝ) * B) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hmB_pos.le
        _ = semilinearRadius L M_q m := div_mul_cancel₀ _ hmB_pos.ne'
    have hbd := semilinear_calderon_fourier_bound_3D hL hMq hε_pos le_rfl hm hq₁_c hq₂_c
      hq₁_b hq₂_b ξ hε_small (fun g h hg hh hsm => by rw [hDtN g h hg hh hsm]; simp)
    have hε_le1 : ε ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have hpow_le : ε ^ (m - 1) ≤ ε := by
      calc ε ^ (m - 1) ≤ ε ^ 1 := pow_le_pow_of_le_one hε_pos.le hε_le1 (by omega)
        _ = ε := pow_one _
    have hC0_eps : C0 * ε ^ (m - 1) ≤ normVal / 2 := by
      have hε_le2 : ε ≤ normVal / (2 * (C0 + 1)) := (min_le_right _ _).trans (min_le_right _ _)
      calc C0 * ε ^ (m - 1)
          ≤ C0 * ε := mul_le_mul_of_nonneg_left hpow_le hC0_nn
        _ ≤ (C0 + 1) * (normVal / (2 * (C0 + 1))) :=
            mul_le_mul (by linarith) hε_le2 hε_pos.le (by linarith)
        _ = normVal / 2 := by field_simp [(by linarith : C0 + 1 ≠ 0)]
    have hrhs_eq : 4 * (((2 : ℝ) ^ m / ((m.factorial : ℝ) * ε ^ m)) *
          (0 * (Real.sqrt (L ^ 3) * (1 + ‖ξ‖) * B)) +
        ((2 : ℝ) ^ m / (m.factorial : ℝ)) *
          (2 * L ^ 3 * M_q * B * (m : ℝ) * dirGreenSupConst L * M_q *
            (2 * (m : ℝ) * B) ^ (2 * m - 1)) * ε ^ (m - 1)) = C0 * ε ^ (m - 1) := by
      dsimp only [C0]; ring
    dsimp only at hbd
    rw [hrhs_eq] at hbd
    linarith
  have hzero := eq_zero_on_closedBox3_of_boxFourier_eq_zero hL (f := fun x => q₁ x - q₂ x)
    (hq₁_c.sub hq₂_c) (fun ξ => by
      have heq : boxFourier3D L (fun x => q₁ x - q₂ x) (-ξ) =
          ∫ x in boxSetND b3 L,
            ((q₁ x - q₂ x : ℝ) : ℂ) * Complex.exp (-Complex.I * (⟪-ξ, x⟫_ℝ : ℂ)) := by
        unfold boxFourier3D
        refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
        rw [mul_comm]
        congr 2
        rw [neg_neg, inner_neg_left]; push_cast; ring
      rw [heq]; exact hfour0 (-ξ))
  intro x hx
  linarith [hzero x hx]

/-- Helper: elementary exponential-dominates-polynomial inequality `t^4 * exp(-t/8) ≤ 98304` for `t
> 0`. -/
lemma rpow_four_mul_exp_neg_eighth_le {t : ℝ} (ht : 0 < t) :
    t ^ 4 * Real.exp (-t / 8) ≤ 98304 := by
  have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ t / 8) 5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at hsum
  simp only [Nat.factorial] at hsum
  have hterm : (t / 8) ^ 4 / 24 ≤ Real.exp (t / 8) := by
    have h1' : 0 ≤ t / 8 := by positivity
    have h2' : 0 ≤ (t / 8) ^ 2 / 2 := by positivity
    have h3' : 0 ≤ (t / 8) ^ 3 / 6 := by positivity
    norm_num at hsum; linarith
  have h4 : t ^ 4 ≤ 98304 * Real.exp (t / 8) := by
    have : (t / 8) ^ 4 / 24 = t ^ 4 / 98304 := by ring
    rw [this, div_le_iff₀ (by norm_num : (0 : ℝ) < 98304)] at hterm
    linarith
  have h5 := mul_le_mul_of_nonneg_right h4 (Real.exp_pos (-t / 8)).le
  have hexp : Real.exp (t / 8) * Real.exp (-t / 8) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  linarith

/-- **HEADLINE THEOREM 2 (Explicit Optimal `O((Real.log (1 / δ))⁻¹)` Logarithmic `H⁻¹(Q_L)`
Stability for the Realizable Weak `H¹ ∩ C` 3D Semilinear Calderón Problem, ALL `m ≥ 2`):**
Because higher-order linearization eliminates CGO remainders completely, noisy nonlinear DtN
measurements with tolerance `0 < δ ≤ 1 / 4` determine `q` in `H⁻¹(Q_L)` with the sharp optimal
exponent `-1` (strictly stronger than the linear CGO `-2/5` exponent)! -/
theorem semilinear_calderon_log_stability_3D
    {L M_q δ : ℝ} (hL : 0 < L) (hMq : 0 ≤ M_q) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 4)
    {m : ℕ} (hm : 2 ≤ m)
    {q₁ q₂ : R3 → ℝ} (hq₁_c : Continuous q₁) (hq₂_c : Continuous q₂)
    (hq₁_b : ∀ x ∈ closedBox3 L, |q₁ x| ≤ M_q) (hq₂_b : ∀ x ∈ closedBox3 L, |q₂ x| ≤ M_q)
    (hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
        (hsm : ‖weakHarmLiftCB hL g hg‖ ≤ semilinearRadius L M_q m),
      |weakSemilinearDtN hL hMq hm hq₁_c hq₁_b hg hsm (embH1 L hL h (hh.of_le (by norm_num))) -
        weakSemilinearDtN hL hMq hm hq₂_c hq₂_b hg hsm (embH1 L hL h (hh.of_le (by norm_num)))| ≤
        δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖)
    {φ : R3 → ℝ} (hφ : ContDiff ℝ 2 φ) (hφ_supp : ∀ x : R3, x ∉ boxSetND b3 L → φ x = 0) :
    let R₀ := semilinearRadius L M_q m
    let t₀ := max (16 * (m : ℝ) * L) (4 * (m : ℝ) * Real.log ((m : ℝ) / R₀ + 1))
    let K_lin := 4 * ((2 : ℝ) ^ m / (m.factorial : ℝ)) *
      (Real.sqrt (L ^ 3) +
        2 * L ^ 3 * M_q * (m : ℝ) * dirGreenSupConst L * M_q * (2 * (m : ℝ)) ^ (2 * m - 1))
    let C_asym := 98304 * K_lin * (1 + 1 / (16 * (m : ℝ) * L)) /
        ((16 * (m : ℝ) * L * Real.pi) ^ (3 / 2 : ℝ)) +
      32 * (m : ℝ) * L * M_q * Real.sqrt (L ^ 3)
    let C_sl := max C_asym (2 * M_q * Real.sqrt (L ^ 3) * max t₀ 1)
    |∫ x in boxSetND b3 L, (q₁ x - q₂ x) * φ x| ≤
      C_sl * (Real.log (1 / δ))⁻¹ * ‖embH1 L hL φ (hφ.of_le (by norm_num))‖ := by
  intro R₀ t₀ K_lin C_asym C_sl
  have hR₀_pos : 0 < R₀ := semilinearRadius_pos hMq m
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_fac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  set t : ℝ := Real.log (1 / δ)
  have ht_ge1 : 1 ≤ t := by
    have h4 : (4 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ_pos]; linarith
    have he4 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
    simpa [t] using Real.log_le_log (Real.exp_pos 1) (he4.trans h4)
  have ht_pos : 0 < t := by linarith
  have hφ_norm_nn : 0 ≤ ‖embH1 L hL φ (hφ.of_le (by norm_num))‖ := norm_nonneg _
  by_cases ht_big : t₀ ≤ t
  · -- Asymptotic regime `t ≥ t₀`: set `R_cut = t / (16 * m * L) ≥ 1`, `ε = exp(-t / (2 * m))`:
    set D : ℝ := 16 * (m : ℝ) * L
    have hD_pos : 0 < D := by dsimp only [D]; positivity
    set R_cut : ℝ := t / D
    have hR_ge1 : 1 ≤ R_cut := by
      rw [le_div_iff₀ hD_pos, one_mul]
      exact (le_max_left _ _).trans ht_big
    have hR_pos : 0 < R_cut := by linarith
    set ε : ℝ := Real.exp (-t / (2 * (m : ℝ)))
    have hε_pos : 0 < ε := Real.exp_pos _
    have hδ_eq : δ = Real.exp (-t) := by
      dsimp only [t]; rw [Real.exp_neg, Real.exp_log (one_div_pos.mpr hδ_pos), one_div, inv_inv]
    set ε_R : ℝ := K_lin * (1 + R_cut) * Real.exp (-t / 8)
    have hK_nn : 0 ≤ K_lin := by
      dsimp only [K_lin]; have := dirGreenSupConst_nonneg L; positivity
    have hεR_nn : 0 ≤ ε_R := by dsimp only [ε_R]; positivity
    have hlow : ∀ ξ : R3, ‖ξ‖ ≤ R_cut →
        ‖boxFourier3D L (fun x => q₁ x - q₂ x) (-ξ)‖ ≤ ε_R := fun ξ hξ => by
      set B : ℝ := Real.exp (L * ‖ξ‖)
      have hLR : L * ‖ξ‖ ≤ t / (16 * (m : ℝ)) := by
        have h1 : L * ‖ξ‖ ≤ L * R_cut := mul_le_mul_of_nonneg_left hξ hL.le
        have h2 : L * R_cut = t / (16 * (m : ℝ)) := by
          dsimp only [R_cut, D]; field_simp [hL.ne', hm_pos.ne']
        linarith
      have hsmall_eps : ε * (m : ℝ) * B ≤ R₀ := by
        have harg : -t / (2 * (m : ℝ)) + L * ‖ξ‖ ≤ -t / (4 * (m : ℝ)) := by
          have hadd : -t / (2 * (m : ℝ)) + t / (16 * (m : ℝ)) = -(7 * t) / (16 * (m : ℝ)) := by
            field_simp [hm_pos.ne']; ring
          have hcmp : -(7 * t) / (16 * (m : ℝ)) ≤ -t / (4 * (m : ℝ)) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
          linarith
        have hexp_le : ε * B ≤ Real.exp (-t / (4 * (m : ℝ))) := by
          dsimp only [ε, B]; rw [← Real.exp_add]; exact Real.exp_le_exp.mpr harg
        have hlog_le : Real.log ((m : ℝ) / R₀ + 1) ≤ t / (4 * (m : ℝ)) := by
          rw [le_div_iff₀ (by positivity : 0 < 4 * (m : ℝ)), mul_comm]
          exact (le_max_right _ _).trans ht_big
        have hrec : Real.exp (-t / (4 * (m : ℝ))) ≤ R₀ / (m : ℝ) := by
          have h1 : (m : ℝ) / R₀ + 1 ≤ Real.exp (t / (4 * (m : ℝ))) := by
            have := Real.exp_le_exp.mpr hlog_le
            rwa [Real.exp_log (by positivity)] at this
          have h2 : (m : ℝ) / R₀ ≤ Real.exp (t / (4 * (m : ℝ))) := by linarith
          have h3 := inv_anti₀ (div_pos hm_pos hR₀_pos) h2
          rwa [inv_div, ← Real.exp_neg, show -(t / (4 * (m : ℝ))) =
            -t / (4 * (m : ℝ)) by ring] at h3
        calc ε * (m : ℝ) * B = (m : ℝ) * (ε * B) := by ring
          _ ≤ (m : ℝ) * (R₀ / (m : ℝ)) := mul_le_mul_of_nonneg_left (hexp_le.trans hrec) hm_pos.le
          _ = R₀ := mul_div_cancel₀ _ hm_pos.ne'
      have hfb := semilinear_calderon_fourier_bound_3D hL hMq hε_pos hδ_pos.le hm hq₁_c hq₂_c
        hq₁_b hq₂_b (-ξ) (by rwa [norm_neg]) hDtN
      dsimp only at hfb
      rw [norm_neg] at hfb
      have hbox_eq : boxFourier3D L (fun x => q₁ x - q₂ x) (-ξ) =
          ∫ x in boxSetND b3 L, ((q₁ x - q₂ x : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (⟪-ξ, x⟫_ℝ : ℂ)) := by
        unfold boxFourier3D
        refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
        rw [mul_comm]
        congr 2
        rw [neg_neg, inner_neg_left]; push_cast; ring
      rw [hbox_eq]
      have hεm : ε ^ m = Real.exp (-t / 2) := by
        dsimp only [ε]; rw [← Real.exp_nat_mul]
        congr 1; field_simp [hm_pos.ne']
      have hterm1 : (1 / ε ^ m) * (δ * (Real.sqrt (L ^ 3) * (1 + ‖ξ‖) * B)) ≤
          Real.sqrt (L ^ 3) * (1 + R_cut) * Real.exp (-t / 8) := by
        rw [hεm, hδ_eq]
        have hcomb : (1 / Real.exp (-t / 2)) * Real.exp (-t) * B ≤ Real.exp (-t / 8) := by
          rw [one_div, ← Real.exp_neg, neg_div, neg_neg, ← Real.exp_add, ← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          have h16 : t / (16 * (m : ℝ)) ≤ t / 32 := by
            apply div_le_div_of_nonneg_left ht_pos.le (by norm_num); linarith
          linarith
        calc (1 / Real.exp (-t / 2)) * (Real.exp (-t) * (Real.sqrt (L ^ 3) * (1 + ‖ξ‖) * B))
            = Real.sqrt (L ^ 3) * (1 + ‖ξ‖) * ((1 / Real.exp (-t / 2)) * Real.exp (-t) * B) :=
              by ring
          _ ≤ Real.sqrt (L ^ 3) * (1 + R_cut) * Real.exp (-t / 8) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _))
                hcomb (by positivity) (by positivity)
      have hterm2 : B * B ^ (2 * m - 1) * ε ^ (m - 1) ≤ Real.exp (-t / 8) := by
        have hB2m : B * B ^ (2 * m - 1) = B ^ (2 * m) := by
          conv_rhs => rw [show 2 * m = (2 * m - 1) + 1 by omega, pow_succ, mul_comm]
        rw [hB2m]
        dsimp only [B, ε]
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have h1 : ((2 * m : ℕ) : ℝ) * (L * ‖ξ‖) ≤ t / 8 := by
          have := mul_le_mul_of_nonneg_left hLR (by positivity : (0 : ℝ) ≤ 2 * (m : ℝ))
          have hsimp : (2 * (m : ℝ)) * (t / (16 * (m : ℝ))) = t / 8 := by
            field_simp [hm_pos.ne']; ring
          push_cast; linarith
        have h2 : ((m - 1 : ℕ) : ℝ) * (-t / (2 * (m : ℝ))) ≤ -t / 4 := by
          have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
            simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ m)
          rw [hm1_cast]
          have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          have hfrac : (1 / 4 : ℝ) ≤ ((m : ℝ) - 1) / (2 * (m : ℝ)) := by
            rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
          have heq : ((m : ℝ) - 1) * (-t / (2 * (m : ℝ))) =
            -(((m : ℝ) - 1) / (2 * (m : ℝ)) * t) := by
            ring
          rw [heq]; nlinarith
        linarith
      have h2m_split : (2 * (m : ℝ) * B) ^ (2 * m - 1) =
        (2 * (m : ℝ)) ^ (2 * m - 1) * B ^ (2 * m - 1) :=
        mul_pow _ _ _
      rw [h2m_split] at hfb
      have hpart1 : ((2 : ℝ) ^ m / ((m.factorial : ℝ) * ε ^ m)) *
            (δ * (Real.sqrt (L ^ 3) * (1 + ‖ξ‖) * B)) ≤
          ((2 : ℝ) ^ m / (m.factorial : ℝ)) * (Real.sqrt (L ^ 3) * (1 +
            R_cut) * Real.exp (-t / 8)) := by
        have heq : ((2 : ℝ) ^ m / ((m.factorial : ℝ) * ε ^ m)) *
              (δ * (Real.sqrt (L ^ 3) * (1 + ‖ξ‖) * B)) =
            ((2 : ℝ) ^ m / (m.factorial : ℝ)) *
              ((1 / ε ^ m) * (δ * (Real.sqrt (L ^ 3) * (1 + ‖ξ‖) * B))) := by
          field_simp [hm_fac_pos.ne', (pow_pos hε_pos m).ne']
        rw [heq]
        exact mul_le_mul_of_nonneg_left hterm1 (by positivity)
      have hpart2 : ((2 : ℝ) ^ m / (m.factorial : ℝ)) *
            (2 * L ^ 3 * M_q * B * (m : ℝ) * dirGreenSupConst L * M_q *
              ((2 * (m : ℝ)) ^ (2 * m - 1) * B ^ (2 * m - 1))) * ε ^ (m - 1) ≤
          ((2 : ℝ) ^ m / (m.factorial : ℝ)) *
            (2 * L ^ 3 * M_q * (m : ℝ) * dirGreenSupConst L * M_q * (2 * (m : ℝ)) ^ (2 * m - 1)) *
            ((1 + R_cut) * Real.exp (-t / 8)) := by
        have hcoeff_nn : 0 ≤ ((2 : ℝ) ^ m / (m.factorial : ℝ)) *
            (2 * L ^ 3 * M_q * (m : ℝ) * dirGreenSupConst L * M_q * (2 * (m : ℝ)) ^ (2 *
              m - 1)) := by
          have := dirGreenSupConst_nonneg L; positivity
        have heq : ((2 : ℝ) ^ m / (m.factorial : ℝ)) *
              (2 * L ^ 3 * M_q * B * (m : ℝ) * dirGreenSupConst L * M_q *
                ((2 * (m : ℝ)) ^ (2 * m - 1) * B ^ (2 * m - 1))) * ε ^ (m - 1) =
            ((2 : ℝ) ^ m / (m.factorial : ℝ)) *
              (2 * L ^ 3 * M_q * (m : ℝ) * dirGreenSupConst L * M_q * (2 * (m : ℝ)) ^ (2 * m - 1)) *
              (B * B ^ (2 * m - 1) * ε ^ (m - 1)) := by ring
        rw [heq]
        have h1R : Real.exp (-t / 8) ≤ (1 + R_cut) * Real.exp (-t / 8) := by
          nlinarith [Real.exp_pos (-t / 8)]
        exact mul_le_mul_of_nonneg_left (hterm2.trans h1R) hcoeff_nn
      refine hfb.trans ?_
      dsimp only [ε_R, K_lin]; linarith
    have hqdiff_bd : ∀ x ∈ closedBox3 L, |q₁ x - q₂ x| ≤ 2 * M_q := fun x hx =>
      (abs_sub _ _).trans (by linarith [hq₁_b x hx, hq₂_b x hx])
    have hstab := h_minus_1_stability_of_boxFourier_ball_bound hL (by positivity : 0 ≤ 2 * M_q)
      hR_pos hεR_nn (hq₁_c.sub hq₂_c) hqdiff_bd hlow hφ hφ_supp
    have hlow_term : ε_R * (R_cut / Real.pi) ^ (3 / 2 : ℝ) ≤
        (98304 * K_lin * (1 + 1 / D) / ((D * Real.pi) ^ (3 / 2 : ℝ))) * t⁻¹ := by
      have h1R : 1 + R_cut ≤ (1 + 1 / D) * t := by
        dsimp only [R_cut]; rw [add_mul, one_mul, one_div, inv_mul_eq_div]; linarith
      have hR32 : (R_cut / Real.pi) ^ (3 / 2 : ℝ) =
          t ^ (3 / 2 : ℝ) / (D * Real.pi) ^ (3 / 2 : ℝ) := by
        dsimp only [R_cut]
        rw [div_div, Real.div_rpow ht_pos.le (by positivity)]
      have ht32 : t ^ (3 / 2 : ℝ) ≤ t ^ 2 := by
        have h := Real.rpow_le_rpow_of_exponent_le ht_ge1 (by norm_num : (3 / 2 : ℝ) ≤ 2)
        rwa [Real.rpow_two] at h
      have hcore : t * t ^ (3 / 2 : ℝ) * Real.exp (-t / 8) ≤ 98304 * t⁻¹ := by
        have h1 : t * t ^ (3 / 2 : ℝ) ≤ t ^ 3 := by
          have hm := mul_le_mul_of_nonneg_left ht32 ht_pos.le
          linarith [show t * t ^ 2 = t ^ 3 by ring]
        have h2 : t * (t * t ^ (3 / 2 : ℝ) * Real.exp (-t / 8)) ≤ 98304 := by
          have h3 : t * (t * t ^ (3 / 2 : ℝ)) ≤ t ^ 4 := by
            have hm := mul_le_mul_of_nonneg_left h1 ht_pos.le
            linarith [show t * t ^ 3 = t ^ 4 by ring]
          have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-t / 8)).le
          linarith [rpow_four_mul_exp_neg_eighth_le ht_pos]
        rw [le_mul_inv_iff₀ ht_pos]
        linarith
      rw [hR32]
      dsimp only [ε_R]
      have hden_pos : 0 < (D * Real.pi) ^ (3 / 2 : ℝ) := by positivity
      calc K_lin * (1 + R_cut) * Real.exp (-t / 8) * (t ^ (3 / 2 : ℝ) / (D * Real.pi) ^ (3 / 2 : ℝ))
          ≤ K_lin * ((1 + 1 / D) * t) * Real.exp (-t / 8) *
              (t ^ (3 / 2 : ℝ) / (D * Real.pi) ^ (3 / 2 : ℝ)) := by
            have hnn : 0 ≤ Real.exp (-t / 8) * (t ^ (3 / 2 : ℝ) / (D * Real.pi) ^ (3 / 2 : ℝ)) := by
              positivity
            have hmul := mul_le_mul_of_nonneg_left h1R hK_nn
            have hmul2 := mul_le_mul_of_nonneg_right hmul hnn
            linarith
        _ = (K_lin * (1 + 1 / D) / (D * Real.pi) ^ (3 / 2 : ℝ)) *
              (t * t ^ (3 / 2 : ℝ) * Real.exp (-t / 8)) := by ring
        _ ≤ (K_lin * (1 + 1 / D) / (D * Real.pi) ^ (3 / 2 : ℝ)) * (98304 * t⁻¹) :=
            mul_le_mul_of_nonneg_left hcore (by positivity)
        _ = (98304 * K_lin * (1 + 1 / D) / ((D * Real.pi) ^ (3 / 2 : ℝ))) * t⁻¹ := by ring
    have htail_term : 2 * M_q * Real.sqrt (L ^ 3) / R_cut =
        (32 * (m : ℝ) * L * M_q * Real.sqrt (L ^ 3)) * t⁻¹ := by
      dsimp only [R_cut, D]
      field_simp [ht_pos.ne', hL.ne', hm_pos.ne']; ring
    have hcomb : ε_R * (R_cut / Real.pi) ^ (3 / 2 : ℝ) + 2 * M_q * Real.sqrt (L ^ 3) / R_cut ≤
        C_sl * t⁻¹ := by
      have h1 : ε_R * (R_cut / Real.pi) ^ (3 / 2 : ℝ) + 2 * M_q * Real.sqrt (L ^ 3) / R_cut ≤
          C_asym * t⁻¹ := by
        rw [htail_term]; dsimp only [C_asym, D] at hlow_term ⊢; linarith
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.mpr ht_pos.le))
    exact hstab.trans (mul_le_mul_of_nonneg_right hcomb hφ_norm_nn)
  · -- Pre-asymptotic regime `1 ≤ t < t₀`: direct Cauchy-Schwarz on `Q_L`!
    push Not at ht_big
    have hcs_raw := sq_integral_mul_le_boxSetND b3 L (f := fun _ => (1 : ℝ)) continuous_const
      hφ.continuous.abs
    have hvol : ∫ _x in boxSetND b3 L, (1 : ℝ) = L ^ 3 := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, volume_boxSetND b3 hL,
        ENNReal.toReal_ofReal (by positivity)]
    simp only [one_mul, one_pow, hvol, sq_abs] at hcs_raw
    have hφ_L1 : ∫ x in boxSetND b3 L, |φ x| ≤
        Real.sqrt (L ^ 3) * ‖embH1 L hL φ (hφ.of_le (by norm_num))‖ := by
      have hφ_L2 : ∫ x in boxSetND b3 L, φ x ^ 2 ≤
          ‖embH1 L hL φ (hφ.of_le (by norm_num))‖ ^ 2 := by
        rw [h1_norm_sq_eq L (embH1 L hL φ (hφ.of_le (by norm_num))),
          h1ValNormSq_embH1 hL (hφ.of_le (by norm_num))]
        unfold h1GradNormSq
        linarith [sq_nonneg ‖h1GradLp L (embH1 L hL φ (hφ.of_le (by norm_num)))‖]
      have hnn : 0 ≤ ∫ x in boxSetND b3 L, |φ x| :=
        setIntegral_nonneg (measurableSet_boxSetND b3 L) fun _ _ => abs_nonneg _
      have hsq : (∫ x in boxSetND b3 L, |φ x|) ^ 2 ≤
          (Real.sqrt (L ^ 3) * ‖embH1 L hL φ (hφ.of_le (by norm_num))‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        exact hcs_raw.trans (mul_le_mul_of_nonneg_left hφ_L2 (by positivity))
      calc ∫ x in boxSetND b3 L, |φ x|
          = Real.sqrt ((∫ x in boxSetND b3 L, |φ x|) ^ 2) := (Real.sqrt_sq hnn).symm
        _ ≤ Real.sqrt ((Real.sqrt (L ^ 3) * ‖embH1 L hL φ (hφ.of_le (by norm_num))‖) ^ 2) :=
            Real.sqrt_le_sqrt hsq
        _ = _ := Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg (L ^ 3)) hφ_norm_nn)
    have hdirect : |∫ x in boxSetND b3 L, (q₁ x - q₂ x) * φ x| ≤
        2 * M_q * Real.sqrt (L ^ 3) * ‖embH1 L hL φ (hφ.of_le (by norm_num))‖ := by
      calc |∫ x in boxSetND b3 L, (q₁ x - q₂ x) * φ x|
          ≤ ∫ x in boxSetND b3 L, |(q₁ x - q₂ x) * φ x| := abs_integral_le_integral_abs
        _ ≤ ∫ x in boxSetND b3 L, 2 * M_q * |φ x| :=
            setIntegral_mono_on
              (integrableOn_boxSetND_of_continuousR b3 L
                (f := fun x => |(q₁ x - q₂ x) * φ x|) ((hq₁_c.sub hq₂_c).mul hφ.continuous).abs)
              (integrableOn_boxSetND_of_continuousR b3 L
                (f := fun x => 2 * M_q * |φ x|) (continuous_const.mul hφ.continuous.abs))
              (measurableSet_boxSetND b3 L)
              (fun x hx => by
                rw [abs_mul]
                have hq1 := hq₁_b x (boxSetND_subset_closedBox3 L hx)
                have hq2 := hq₂_b x (boxSetND_subset_closedBox3 L hx)
                exact mul_le_mul_of_nonneg_right
                  ((abs_sub _ _).trans (by linarith)) (abs_nonneg _))
        _ = 2 * M_q * ∫ x in boxSetND b3 L, |φ x| := integral_const_mul _ _
        _ ≤ 2 * M_q * (Real.sqrt (L ^ 3) * ‖embH1 L hL φ (hφ.of_le (by norm_num))‖) :=
            mul_le_mul_of_nonneg_left hφ_L1 (by positivity)
        _ = _ := by ring
    have ht_le : t ≤ max t₀ 1 := le_trans ht_big.le (le_max_left _ _)
    have h1_le : 1 ≤ max t₀ 1 * t⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div ht_pos]; exact ht_le
    have hC_ge : 2 * M_q * Real.sqrt (L ^ 3) ≤ C_sl * t⁻¹ := by
      calc 2 * M_q * Real.sqrt (L ^ 3)
          = 2 * M_q * Real.sqrt (L ^ 3) * 1 := (mul_one _).symm
        _ ≤ 2 * M_q * Real.sqrt (L ^ 3) * (max t₀ 1 * t⁻¹) :=
            mul_le_mul_of_nonneg_left h1_le (by positivity)
        _ = (2 * M_q * Real.sqrt (L ^ 3) * max t₀ 1) * t⁻¹ := by ring
        _ ≤ C_sl * t⁻¹ := mul_le_mul_of_nonneg_right (le_max_right _ _) (inv_nonneg.mpr ht_pos.le)
    exact hdirect.trans (mul_le_mul_of_nonneg_right hC_ge hφ_norm_nn)

/-- Concrete smooth 1D bump function supported inside `(-1/4, 1/4)` with value `1` on `[-1/8,
1/8]`. -/
def slBump1D : ContDiffBump (0 : ℝ) where
  rIn := 1 / 8
  rOut := 1 / 4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Concrete smooth 3D bump potential `slBump3D x = slBump1D (x 0) * slBump1D (x 1) * slBump1D (x
2)`. -/
def slBump3D (x : R3) : ℝ :=
  slBump1D (x 0) * slBump1D (x 1) * slBump1D (x 2)

lemma slBump3D_contDiff : ContDiff ℝ (⊤ : ℕ∞) slBump3D := by
  unfold slBump3D
  have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : R3 => slBump1D (x 0)) :=
    (slBump1D.contDiff (n := (⊤ : ℕ∞))).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : R3 => slBump1D (x 1)) :=
    (slBump1D.contDiff (n := (⊤ : ℕ∞))).comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun x : R3 => slBump1D (x 2)) :=
    (slBump1D.contDiff (n := (⊤ : ℕ∞))).comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  exact (h0.mul h1).mul h2

/-- **HEADLINE THEOREM 3 (Concrete Non-Vacuous Witness Including `cornerSqTrace`):**
On `Q_1` with `m = 2`, `M_q = 1`, `q₁ = slBump3D`, `q₂ = 0`:
1. `q₁ 0 = 1 ≠ 0 = q₂ 0`;
2. There exists `c_corner > 0` such that the rescaled corner-singularity trace
   `g_corner x = c_corner * cornerSqTrace 1 x` (whose classical Dirichlet problem has NO global
   `C²` solution at the corners!) satisfies the contraction threshold and admits a realizable
   weak `H¹(Q_1) ∩ C(closedBox3 1)` solution `u` to `-Δ u + q₁ u² = 0` with exact boundary trace
   `u - embH1 g_corner ∈ H10Box3 1`;
3. `(q₁, 2)` and `(q₂, 2)` generate **DISTINCT** nonlinear weak `H¹` DtN maps! -/
theorem concrete_semilinear_calderon_witness_3D :
    let hL : (0 : ℝ) < 1 := by norm_num
    let hMq : (0 : ℝ) ≤ 1 := by norm_num
    let hm : 2 ≤ (2 : ℕ) := le_rfl
    let hq₁_c : Continuous slBump3D := slBump3D_contDiff.continuous
    let hq₁_b : ∀ x ∈ closedBox3 1, |slBump3D x| ≤ 1 := fun x _ => by
      unfold slBump3D
      have h0 : 0 ≤ slBump1D (x 0) := slBump1D.nonneg
      have h1 : 0 ≤ slBump1D (x 1) := slBump1D.nonneg
      have h2 : 0 ≤ slBump1D (x 2) := slBump1D.nonneg
      have l0 : slBump1D (x 0) ≤ 1 := slBump1D.le_one
      have l1 : slBump1D (x 1) ≤ 1 := slBump1D.le_one
      have l2 : slBump1D (x 2) ≤ 1 := slBump1D.le_one
      rw [abs_of_nonneg (by positivity)]
      exact (mul_le_mul (mul_le_mul l0 l1 h1 zero_le_one) l2 h2
        (mul_nonneg zero_le_one zero_le_one)).trans_eq (by norm_num)
    (slBump3D 0 = 1) ∧
    (∃ (c : ℝ) (_ : 0 < c)
       (hg : ContDiff ℝ 2 (fun x : R3 => c * cornerSqTrace 1 x))
       (hsm : ‖weakHarmLiftCB hL (fun x : R3 => c * cornerSqTrace 1 x) hg‖ ≤
         semilinearRadius 1 1 2),
      weakSemilinearSolH1 hL hMq hm hq₁_c hq₁_b hg hsm -
        embH1 1 hL (fun x : R3 => c * cornerSqTrace 1 x) (hg.of_le (by norm_num)) ∈
        H10Box3 1 hL) ∧
    (∃ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
       (hsm : ‖weakHarmLiftCB hL g hg‖ ≤ semilinearRadius 1 1 2),
      weakSemilinearDtN hL hMq hm hq₁_c hq₁_b hg hsm
          (embH1 1 hL h (hh.of_le (by norm_num))) ≠
        weakSemilinearDtN hL hMq hm (q := fun _ => (0 : ℝ)) continuous_const
          (fun _ _ => by norm_num) hg hsm
          (embH1 1 hL h (hh.of_le (by norm_num)))) := by
  intro hL hMq hm hq₁_c hq₁_b
  have hb0 : slBump1D 0 = 1 := slBump1D.one_of_mem_closedBall (by simp [slBump1D])
  have hw0 : slBump3D 0 = 1 := by
    unfold slBump3D; simp only [PiLp.zero_apply, hb0]; norm_num
  refine ⟨hw0, ?_, ?_⟩
  · -- Part 2: Nonzero rescaling of `cornerSqTrace 1` is realizably solvable in `H¹(Q_1) ∩ C`!
    have hcorn_cd : ContDiff ℝ 2 (cornerSqTrace 1) := (contDiff_cornerSqTrace 1).of_le (by simp)
    set M₀ : ℝ := ‖weakHarmLiftCB hL (cornerSqTrace 1) hcorn_cd‖
    set R₀ : ℝ := semilinearRadius 1 1 2
    have hR₀_pos : 0 < R₀ := semilinearRadius_pos hMq 2
    set c : ℝ := R₀ / (M₀ + 1)
    have hc_pos : 0 < c :=
      div_pos hR₀_pos (by linarith [norm_nonneg (weakHarmLiftCB hL (cornerSqTrace 1) hcorn_cd)])
    have hgc : ContDiff ℝ 2 (fun x : R3 => c * cornerSqTrace 1 x) := contDiff_const.mul hcorn_cd
    have hsm : ‖weakHarmLiftCB hL (fun x : R3 => c * cornerSqTrace 1 x) hgc‖ ≤ R₀ := by
      have hscale : weakHarmLiftCB hL (fun x : R3 => c * cornerSqTrace 1 x) hgc =
          c • weakHarmLiftCB hL (cornerSqTrace 1) hcorn_cd := by
        ext x
        simp only [weakHarmLiftCB, ContinuousMap.coe_mk, ContinuousMap.coe_smul, Pi.smul_apply,
          smul_eq_mul, weakHarmLiftC]
        have hlap : laplacianR (fun y : R3 => c * cornerSqTrace 1 y) =
            fun y => c * laplacianR (cornerSqTrace 1) y := by
          ext y
          have hdir : ∀ j : Fin 3, dirDerivR b3 j (dirDerivR b3 j (fun z =>
            c * cornerSqTrace 1 z)) y =
              c * dirDerivR b3 j (dirDerivR b3 j (cornerSqTrace 1)) y := fun j => by
            have hd1 : dirDerivR b3 j (fun z => c * cornerSqTrace 1 z) =
                fun z => c * dirDerivR b3 j (cornerSqTrace 1) z := by
              ext z; unfold dirDerivR
              have hfd := (hcorn_cd.differentiable (by norm_num) z).hasFDerivAt.const_mul c
              rw [hfd.fderiv]; simp
            rw [hd1]
            have hcd1 : ContDiff ℝ 1 (dirDerivR b3 j (cornerSqTrace 1)) := by
              unfold dirDerivR
              exact (ContinuousLinearMap.apply ℝ ℝ (b3 j)).contDiff.comp
                (hcorn_cd.fderiv_right (by norm_num))
            have hfd2 := (hcd1.differentiable (by norm_num) y).hasFDerivAt.const_mul c
            change (fderiv ℝ (fun z => c * dirDerivR b3 j (cornerSqTrace 1) z) y) (b3 j) = _
            rw [hfd2.fderiv]; simp [dirDerivR]
          unfold laplacianR; simp_rw [hdir, ← Finset.mul_sum]
        rw [hlap, dirichletGreenC_smul hL c]; ring
      rw [hscale, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
      dsimp only [c, M₀]
      have hM_nn : 0 ≤ ‖weakHarmLiftCB hL (cornerSqTrace 1) hcorn_cd‖ := norm_nonneg _
      have hle : R₀ / (‖weakHarmLiftCB hL (cornerSqTrace 1) hcorn_cd‖ + 1) *
          ‖weakHarmLiftCB hL (cornerSqTrace 1) hcorn_cd‖ ≤
          R₀ / (‖weakHarmLiftCB hL (cornerSqTrace 1) hcorn_cd‖ + 1) *
          (‖weakHarmLiftCB hL (cornerSqTrace 1) hcorn_cd‖ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hR₀_pos.le (by linarith))
      rwa [div_mul_cancel₀ _ (by linarith : ‖weakHarmLiftCB hL (cornerSqTrace 1) hcorn_cd‖ + 1 ≠ 0)]
        at hle
    exact ⟨c, hc_pos, hgc, hsm, weakSemilinearSolH1_sub_mem hL hMq hm hq₁_c hq₁_b hgc hsm⟩
  · -- Part 3: Distinct nonlinear DtN maps `(slBump3D, 2)` vs `(0, 2)` via uniqueness!
    by_contra hall
    push Not at hall
    have huniq := semilinear_calderon_uniqueness_3D hL hMq hm hq₁_c
      (q₂ := fun _ => (0 : ℝ)) continuous_const hq₁_b (fun _ _ => by norm_num) hall
    have h0_mem : (0 : R3) ∈ closedBox3 1 :=
      boxSetND_subset_closedBox3 1 (fun j => by simp [b3]; norm_num)
    have h0_eq := huniq 0 h0_mem
    linarith

end SemilinearUniquenessAndLogStability3D

end MathlibExt.Analysis.Scattering.SemilinearCalderon3D
