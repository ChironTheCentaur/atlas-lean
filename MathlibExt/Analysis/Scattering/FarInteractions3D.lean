/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ScatCommutatorBound3D

/-!
# Far normal interactions between boxes (tensor rigidity, rung 4f-B2)

The far part of the normal operator `N = B_F^* B_F` between a box `i` of rung 4a's partition and
its non-neighbours, and the far half of the commutator `[φ_i, N]`, in the `H-off` shape that rung
4f-A's `star_op_assembly` (`ScatStarOpAssembly3D`) consumes:

  `∑_{i ∈ s} o_i² ≤ Co² · U / R²`,  `o_i = ‖φ_i N_far,i u‖_{H¹_i}`.

Interface version 4 (`INTERFACE_4F.md`): `H-dec` is taken on `χ̃_i A_{F,i}(φ_i u)` with `χ̃_i = 1`
on the `2R`-neighbourhood of box `i`, so the other half `N_far,i (φ_i u)` of the commutator is cut
away and only `φ_i N_far,i u` is left; `hoff_add` covers the case without the output cut (two
terms, factor `2`).

## Main results

* `finite_box_schur`: the Schur test on a finite set of 4a's boxes, kernel `e^{-κ · dsc(i, j)}`,
  row and column sums `≤ C_W(κ) = countConst κ` (rung 4g's `counting_bound`).
* `far_h1_sum` (abstract pair operators): if every far pair `(i, j)` (`far i j → D ≤ dsc(i, j)`)
  has an operator `T i j` on `L²` with `‖T i j w‖ ≤ a₀ e^{-κ dsc(i,j)} ‖w‖` and weak derivative
  bound `|⟨∂ₘ ψ, T i j w⟩| ≤ a₁ e^{-κ dsc(i,j)} ‖w‖ ‖ψ‖`, then the far sums
  `v i = ∑_{j ∈ s, far i j} T i j (w j)` satisfy
  `∑ᵢ ∫ (1 + π²|ξ|²) |𝓕 v i|² ≤ (a₀² + 3 a₁²/4) (C_W(κ/2) e^{-κ D/2})² ∑ⱼ ‖w j‖²`.
  Half of the rate pays for the Whitney counting, the other half is `e^{-κD/2}`.
* `TrueNormalKernelDecay` (**named hypothesis**, until rung 4d0 lands): for every far pair, the
  kernel of `φ_i N φ_j` in box `i`'s chart is in rung 4c's class `CExpKernel` with constant
  `A e^{-κ dsc(i,j)}` (size `e^{-c|Δ|}|Δ|⁻¹`, gradient `e^{-c|Δ|}|Δ|⁻²`, the W-A(a) shape with the
  pair's scattering separation as a prefactor).
* `far_h1_sum_kernel`: `far_h1_sum` with the constants of 4c (`a₀ = 2(4π/c²)A`, `a₁ = 2(4π/c)A`).
* `hoff_of_decay`, `hoff_far`: with `D ≥ τ R` and `∑ ‖w j‖² ≤ Λ U`, the `H-off` shape
  `∑ o_i² ≤ Co² U / R²` with `Co = 2 √(Q Λ) / (κ τ)`, `Q = (a₀² + 3a₁²/4) C_W(κ/2)²`.
* `hoff_add`: two far terms (commutator without the output cut), factor `2`.
* Interface v6 (REVIEW_1704): `farτ` (far `:⇔ dsc(i, j) ≥ τR`, `τ` absolute); `invChart`, the
  `1/x` box chart, with `invChart_eq_chartChange` (two boxes' charts differ by an exact affine map)
  and `abs_inv_sub_eq_chart`; `farOpJ` and **`hoff_far_tau`**: the pieces stay in their own charts
  and the chart change `J i j` (`‖J i j‖ ≤ e^{p·dsc(i,j)}`) goes into the pair operator, rate
  `κ - p`; `Co = 2 √(Q Λ) / ((κ - p) τ)` with `Λ` the local C3 ratio.
* Near weight ratio on the collar (v6, H-ovl's `Λ'` for the `τR` near set; it replaces 4f-C's
  meeting-box `weight_ge_neighbour`, #1698): `x_mem_near`, `rpow_le_near`, `weight_le_near`
  (`x_w^{2r-4} ≤ ((1+η)/(1-η))^{|2r-4|} x_z^{2r-4}` when both are within `D` of `1/x_j` in `1/x`
  and `D x_j ≤ η < 1`; on the collar `η ≤ (4/3 + τ) R δ₀`, so `Λ' = 1 + O(τ R δ₀)`),
  `abs_inv_near_le`; control `near_ratio_unbounded` (no uniform ratio without `D x_j < 1`).
* `dsc_le_chart`: on box `b`'s band the `1/x` chart distance is `≥ dsc(z, z')/5` (point level).
* Far pairs (quasi-triangle step, for the frozen tail and the true-kernel decay alike):
  `dsc_ge_half_dscB` (`dsc(z, z') ≥ dsc(b, b')/2 - 6r` on `scatBox b r × scatBox b' r` in the
  bands), `chart_ge_dscB_of_far` (`dsc(b, b') ≥ 24r` ⇒ `dsc(z, z') ≥ dsc(b, b')/4` and chart
  distance `≥ dsc(b, b')/20`), `chart_ge_dscB_phiOf` (4a's boxes, `farτ R 48`).
* `chart_le_dsc` (reverse comparison): `‖ΔZ‖ ≤ (4 + 4 D_Y) dsc(z, z')` on box `b`'s band when
  `|Δy|₁ ≤ D_Y`.
* Controls: `hoff_fails_without_decay` (a factor that does not decay in `R`, e.g. rate `κ = 0`
  or a threshold `D` that does not grow with `R`, cannot give the `1/R²` shape) and rung 4g's
  `not_summable_counting_zero` (at rate `0` the box sum is not even finite).

## Scope

The decomposition `φ_i N_far,i u = ∑_{j far} (φ_i N φ_j)(φ_j u)`, written in box `i`'s chart, is
the hypothesis `v i = ∑ …` (as in rung 4g: its discharge for `u` supported in the band is owed by
4f); the inputs `w j` are the pieces `φ_j u` transported to the chart in which `T i j` acts, and
`∑ ‖w j‖² ≤ Λ U` (measure and Jacobian ratios, 4f-C's C3) is a hypothesis. The `H¹` weight is
`halfWeight 1 = (1 + π²|ξ|²)^{1/2}` on `𝓕₂`; the conversion to 4f-A's weight `w_F` is 4f-C's C1.
Scalar fields; `6 × 6` kernels go entry by entry (`ScatCommutatorBound3D.sum_sq_matrix_le`).
That the true normal kernel obeys `TrueNormalKernelDecay` is NOT proved here (rung 4d0).
Constants are not sharp.

No mathematical novelty is claimed. The method follows P. Stefanov, G. Uhlmann, A. Vasy
(J. Anal. Math. 136 (2018), arXiv:1410.5145) and G. Uhlmann, A. Vasy (Invent. Math. 205 (2016)).
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.FarInteractions3D

open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D (E3)
open MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D
open MathlibExt.Analysis.Scattering.ScatBoxPartition3D (Idx baseOf)
open MathlibExt.Analysis.Scattering.WhitneyBoxSchur3D (dscB countConst counting_bound
  counting_bound_col schur_sq)
open MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D (wSq WInt halfWeight)
open MathlibExt.Analysis.Scattering.WeakDerivToFourierH1_3D (wSq_le_of_weak ej)
open MeasureTheory Real SchwartzMap LineDeriv
open scoped ComplexInnerProductSpace

local notation "L2" => Lp (α := E3) ℂ 2

local notation "𝓕₂" => Lp.fourierTransformₗᵢ E3 ℂ

/-- The Whitney kernel `e^{-κ · dsc(i, j)}` between 4a's boxes at scale `R` (`L = 4R/3`). -/
def wK (R κ : ℝ) (i j : Idx) : ℝ := exp (-κ * dscB (baseOf (4 * R / 3) i) (baseOf (4 * R / 3) j))

theorem wK_pos (R κ : ℝ) (i j : Idx) : 0 < wK R κ i j := exp_pos _

theorem countConst_pos {κ R : ℝ} (hκ : 0 < κ) (hR : 1 ≤ R) : 0 < countConst κ := by
  have hL : 4 / 3 ≤ 4 * R / 3 := by linarith
  have h := (counting_bound hκ hL (0, 0, 0)).1
  exact (h.tsum_pos (fun j => (exp_pos _).le) (0, 0, 0) (exp_pos _)).trans_le
    (counting_bound hκ hL (0, 0, 0)).2

/-! ## The Schur test on finitely many boxes -/

/-- **Finite box Schur test.** For a finite set `s` of 4a's boxes, `κ > 0`, `R ≥ 1` and any
`a : Idx → ℝ`, `∑_{i∈s} (∑_{j∈s} e^{-κ dsc(i,j)} |a j|)² ≤ C_W(κ)² ∑_{j∈s} (a j)²`. -/
theorem finite_box_schur {R κ : ℝ} (hR : 1 ≤ R) (hκ : 0 < κ) (s : Finset Idx) (a : Idx → ℝ) :
    ∑ i ∈ s, (∑ j ∈ s, wK R κ i j * |a j|) ^ 2 ≤ countConst κ ^ 2 * ∑ j ∈ s, a j ^ 2 := by
  have hL : 4 / 3 ≤ 4 * R / 3 := by linarith
  set a' : Idx → ℝ := fun j => if j ∈ s then |a j| else 0 with ha'
  have ha'0 : ∀ j, j ∉ s → a' j = 0 := fun j hj => by simp [ha', hj]
  set b : Idx → ℝ := fun i => ∑ j ∈ s, wK R κ i j * |a j|
  have hKa : ∀ i, Summable fun j => wK R κ i j * a' j := fun i =>
    summable_of_ne_finset_zero (s := s) fun j hj => by simp [ha'0 j hj]
  have hsum : ∀ i, ∑' j, wK R κ i j * a' j = b i := fun i => by
    rw [tsum_eq_sum (s := s) fun j hj => by simp [ha'0 j hj]]
    exact Finset.sum_congr rfl fun j hj => by simp [ha', hj]
  have h := schur_sq (K := wK R κ) (a := a') (b := b) (countConst_pos hκ hR)
    (fun i j => (wK_pos R κ i j).le)
    (fun i => Finset.sum_nonneg fun j _ => mul_nonneg (wK_pos R κ i j).le (abs_nonneg _))
    (fun i => counting_bound hκ hL i) (fun j => counting_bound_col hκ hL j)
    (summable_of_ne_finset_zero (s := s) fun j hj => by simp [ha'0 j hj]) hKa
    (fun i => (hsum i).ge)
  have ha2 : ∑' j, a' j ^ 2 = ∑ j ∈ s, a j ^ 2 := by
    rw [tsum_eq_sum (s := s) fun j hj => by simp [ha'0 j hj]]
    exact Finset.sum_congr rfl fun j hj => by simp [ha', hj]
  calc ∑ i ∈ s, b i ^ 2 ≤ ∑' i, b i ^ 2 := h.1.sum_le_tsum s fun i _ => sq_nonneg _
    _ ≤ countConst κ ^ 2 * ∑' j, a' j ^ 2 := h.2
    _ = _ := by rw [ha2]

/-! ## The far sum, for abstract pair operators -/

/-- The far sum `v i = ∑_{j ∈ s, far i j} T i j (w j)` (box `i`'s far interactions). -/
def farSum (s : Finset Idx) (far : Idx → Idx → Prop) [DecidableRel far]
    (T : Idx → Idx → L2 →L[ℂ] L2) (w : Idx → L2) (i : Idx) : L2 :=
  ∑ j ∈ s.filter (far i), T i j (w j)

/-- Splitting the rate: on a far pair `e^{-κ d} ≤ e^{-κ D/2} e^{-(κ/2) d}`. -/
theorem exp_far_le {κ D d : ℝ} (hκ : 0 ≤ κ) (hD : D ≤ d) :
    exp (-κ * d) ≤ exp (-(κ * D / 2)) * exp (-(κ / 2) * d) := by
  rw [← exp_add]; apply exp_le_exp.2; nlinarith

/-- Pointwise bound of a far sum by the Whitney kernel. -/
theorem far_sum_le {R κ D a : ℝ} (hκ : 0 ≤ κ) (ha : 0 ≤ a) (s : Finset Idx)
    (far : Idx → Idx → Prop) [DecidableRel far]
    (hfar : ∀ i j, far i j → D ≤ dscB (baseOf (4 * R / 3) i) (baseOf (4 * R / 3) j))
    (w : Idx → L2) (n : Idx → Idx → ℝ) (hn : ∀ i j, far i j → n i j ≤ a * wK R κ i j * ‖w j‖)
    (i : Idx) :
    ∑ j ∈ s.filter (far i), n i j ≤
      a * exp (-(κ * D / 2)) * ∑ j ∈ s, wK R (κ / 2) i j * |‖w j‖| := by
  rw [Finset.mul_sum]
  calc ∑ j ∈ s.filter (far i), n i j
      ≤ ∑ j ∈ s.filter (far i), a * exp (-(κ * D / 2)) * (wK R (κ / 2) i j * |‖w j‖|) := by
        refine Finset.sum_le_sum fun j hj => (hn i j (Finset.mem_filter.1 hj).2).trans ?_
        rw [abs_norm, show a * exp (-(κ * D / 2)) * (wK R (κ / 2) i j * ‖w j‖) =
          a * (exp (-(κ * D / 2)) * wK R (κ / 2) i j) * ‖w j‖ by ring]
        gcongr
        exact exp_far_le hκ (hfar i j (Finset.mem_filter.1 hj).2)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun j _ _ => by have := wK_pos R (κ / 2) i j; positivity

/-- **Far interactions in `H¹`, abstract form.** Every far pair (`far i j → D ≤ dsc(i, j)`) has an
`L²` operator `T i j` with `‖T i j w‖ ≤ a₀ e^{-κ dsc} ‖w‖` and weak derivative bound
`|⟨∂ₘ ψ, T i j w⟩| ≤ a₁ e^{-κ dsc} ‖w‖ ‖ψ‖`. Then the far sums satisfy
`∑_{i∈s} ∫ (1 + π²|ξ|²)|𝓕 v i|² ≤ (a₀² + 3a₁²/4)(C_W(κ/2) e^{-κD/2})² ∑_{j∈s} ‖w j‖²`. -/
theorem far_h1_sum {R κ D a₀ a₁ : ℝ} (hR : 1 ≤ R) (hκ : 0 < κ) (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁)
    (s : Finset Idx) (far : Idx → Idx → Prop) [DecidableRel far]
    (hfar : ∀ i j, far i j → D ≤ dscB (baseOf (4 * R / 3) i) (baseOf (4 * R / 3) j))
    (T : Idx → Idx → L2 →L[ℂ] L2) (w : Idx → L2)
    (hT0 : ∀ i j, far i j → ∀ w : L2, ‖T i j w‖ ≤ a₀ * wK R κ i j * ‖w‖)
    (hT1 : ∀ i j, far i j → ∀ (m : Fin 3) (w : L2) (ψ : 𝓢(E3, ℂ)),
      ‖⟪(∂_{ej m} ψ).toLp 2, T i j w⟫‖ ≤ a₁ * wK R κ i j * ‖w‖ * ‖ψ.toLp 2‖) :
    (∀ i, WInt (halfWeight 1) (𝓕₂ (farSum s far T w i))) ∧
      ∑ i ∈ s, wSq (halfWeight 1) (𝓕₂ (farSum s far T w i)) ≤
        (a₀ ^ 2 + 3 * a₁ ^ 2 / 4) * (countConst (κ / 2) * exp (-(κ * D / 2))) ^ 2 *
          ∑ j ∈ s, ‖w j‖ ^ 2 := by
  set E := exp (-(κ * D / 2))
  set b : Idx → ℝ := fun i => ∑ j ∈ s, wK R (κ / 2) i j * |‖w j‖|
  have hb0 : ∀ i, 0 ≤ b i := fun i => Finset.sum_nonneg fun j _ => by
    have := wK_pos R (κ / 2) i j; positivity
  -- the `L²` part
  have hL2 : ∀ i, ‖farSum s far T w i‖ ≤ a₀ * E * b i := fun i =>
    (norm_sum_le _ _).trans (far_sum_le hκ.le ha₀ s far hfar w (fun i j => ‖T i j (w j)‖)
      (fun i j h => hT0 i j h (w j)) i)
  -- the weak derivative part
  have hW : ∀ i (m : Fin 3) (ψ : 𝓢(E3, ℂ)),
      ‖⟪(∂_{ej m} ψ).toLp 2, farSum s far T w i⟫‖ ≤ (a₁ * E * b i) * ‖ψ.toLp 2‖ := by
    intro i m ψ
    rw [farSum, inner_sum]
    refine (norm_sum_le _ _).trans ?_
    have hψ := norm_nonneg (ψ.toLp 2 volume)
    have h := far_sum_le (a := a₁ * ‖ψ.toLp 2 volume‖) hκ.le (mul_nonneg ha₁ hψ) s far hfar w
      (fun i j => ‖⟪(∂_{ej m} ψ).toLp 2, T i j (w j)⟫‖)
      (fun i j h => (hT1 i j h m (w j) ψ).trans_eq
        (show a₁ * wK R κ i j * ‖w j‖ * ‖ψ.toLp 2 volume‖ =
          a₁ * ‖ψ.toLp 2 volume‖ * wK R κ i j * ‖w j‖ by ring)) i
    exact h.trans_eq (by ring)
  have hC1 : ∀ i, 0 ≤ a₁ * E * b i := fun i => by have := hb0 i; positivity
  have hone : ∀ i, WInt (halfWeight 1) (𝓕₂ (farSum s far T w i)) ∧
      wSq (halfWeight 1) (𝓕₂ (farSum s far T w i)) ≤
        (a₀ ^ 2 + 3 * a₁ ^ 2 / 4) * E ^ 2 * b i ^ 2 := by
    intro i
    have h := wSq_le_of_weak zero_le_one (farSum s far T w i) (C := fun _ => a₁ * E * b i)
      (fun _ => hC1 i) (fun m ψ => hW i m ψ)
    refine ⟨h.1, h.2.trans ?_⟩
    have h0 : ‖farSum s far T w i‖ ^ 2 ≤ (a₀ * E * b i) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hL2 i) 2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith
  refine ⟨fun i => (hone i).1, ?_⟩
  have hS := finite_box_schur hR (half_pos hκ) s (fun j => ‖w j‖)
  calc ∑ i ∈ s, wSq (halfWeight 1) (𝓕₂ (farSum s far T w i))
      ≤ ∑ i ∈ s, (a₀ ^ 2 + 3 * a₁ ^ 2 / 4) * E ^ 2 * b i ^ 2 :=
        Finset.sum_le_sum fun i _ => (hone i).2
    _ = (a₀ ^ 2 + 3 * a₁ ^ 2 / 4) * E ^ 2 * ∑ i ∈ s, b i ^ 2 := by rw [Finset.mul_sum]
    _ ≤ (a₀ ^ 2 + 3 * a₁ ^ 2 / 4) * E ^ 2 * (countConst (κ / 2) ^ 2 * ∑ j ∈ s, ‖w j‖ ^ 2) := by
        gcongr
    _ = _ := by ring

/-! ## The named kernel hypothesis -/

/-- **Named hypothesis (until rung 4d0 lands): decay of the true normal kernel between far
boxes.** For every far pair `(i, j)` the kernel `K i j` of `φ_i N φ_j`, written in box `i`'s chart,
is in rung 4c's class with constant `A e^{-κ dsc(i, j)}`:
`|K i j x y| ≤ A e^{-κ dsc(i,j)} e^{-c|x-y|}|x - y|⁻¹`, gradient `… |x - y|⁻²`. -/
def TrueNormalKernelDecay (R : ℝ) (far : Idx → Idx → Prop) (K : Idx → Idx → E3 → E3 → ℂ)
    (K' : Idx → Idx → E3 → E3 → (E3 →L[ℝ] ℂ)) (A κ c : ℝ) : Prop :=
  ∀ i j, far i j → CExpKernel (K i j) (K' i j) (A * wK R κ i j) c

/-- The pair operators of a kernel family satisfying `TrueNormalKernelDecay` (zero on near
pairs, which belong to the near terms of 4f-A's `H-dec`). -/
def farOp {R : ℝ} {far : Idx → Idx → Prop} [DecidableRel far] {K : Idx → Idx → E3 → E3 → ℂ}
    {K' : Idx → Idx → E3 → E3 → (E3 →L[ℝ] ℂ)} {A κ c : ℝ}
    (hK : TrueNormalKernelDecay R far K K' A κ c) (i j : Idx) : L2 →L[ℂ] L2 :=
  if h : far i j then (hK i j h).op else 0

/-- **Far interactions in `H¹` from the kernel hypothesis.** With `TrueNormalKernelDecay`, the far
sums `v i = ∑_{j far} (φ_i N φ_j)(w j)` satisfy
`∑_{i∈s} ∫ (1 + π²|ξ|²)|𝓕 v i|² ≤ (a₀² + 3a₁²/4)(C_W(κ/2) e^{-κD/2})² ∑_{j∈s} ‖w j‖²`,
`a₀ = 2(4π/c²)A`, `a₁ = 2(4π/c)A`. -/
theorem far_h1_sum_kernel {R κ D A c : ℝ} (hR : 1 ≤ R) (hκ : 0 < κ) (hA : 0 ≤ A) (hc : 0 < c)
    (s : Finset Idx) (far : Idx → Idx → Prop) [DecidableRel far]
    (hfar : ∀ i j, far i j → D ≤ dscB (baseOf (4 * R / 3) i) (baseOf (4 * R / 3) j))
    {K : Idx → Idx → E3 → E3 → ℂ} {K' : Idx → Idx → E3 → E3 → (E3 →L[ℝ] ℂ)}
    (hK : TrueNormalKernelDecay R far K K' A κ c) (w : Idx → L2) :
    (∀ i, WInt (halfWeight 1) (𝓕₂ (farSum s far (farOp hK) w i))) ∧
      ∑ i ∈ s, wSq (halfWeight 1) (𝓕₂ (farSum s far (farOp hK) w i)) ≤
        ((2 * (4 * π / c ^ 2) * A) ^ 2 + 3 * (2 * (4 * π / c) * A) ^ 2 / 4) *
          (countConst (κ / 2) * exp (-(κ * D / 2))) ^ 2 * ∑ j ∈ s, ‖w j‖ ^ 2 := by
  refine far_h1_sum hR hκ (by positivity) (by positivity) s far hfar (farOp hK) w
    (fun i j h u => ?_) (fun i j h m u ψ => ?_)
  · simp only [farOp, h, ↓reduceDIte]
    exact ((hK i j h).norm_op_le u).trans_eq (by ring)
  · simp only [farOp, h, ↓reduceDIte]
    refine ((hK i j h).weak_bound (ej m) u ψ).trans_eq ?_
    rw [show ‖ej m‖ = 1 by simp [ej]]; ring

/-! ## The `H-off` shape of 4f-A -/

/-- `R² e^{-a R} ≤ (2 / a)²` for `a > 0`, `R ≥ 0`. -/
theorem sq_mul_exp_neg_le {a R : ℝ} (ha : 0 < a) (hR : 0 ≤ R) :
    R ^ 2 * exp (-(a * R)) ≤ (2 / a) ^ 2 := by
  have h1 : a * R / 2 ≤ exp (a * R / 2) := by linarith [add_one_le_exp (a * R / 2)]
  have h2 : (a * R / 2) ^ 2 ≤ exp (a * R) := by
    have := pow_le_pow_left₀ (by positivity) h1 2
    rwa [← exp_nat_mul, show ((2 : ℕ) : ℝ) * (a * R / 2) = a * R by push_cast; ring] at this
  have h3 : R ^ 2 = (2 / a) ^ 2 * (a * R / 2) ^ 2 := by field_simp
  rw [h3, mul_assoc]
  have h4 : (a * R / 2) ^ 2 * exp (-(a * R)) ≤ 1 := by
    rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]; exact h2
  calc (2 / a) ^ 2 * ((a * R / 2) ^ 2 * exp (-(a * R))) ≤ (2 / a) ^ 2 * 1 := by gcongr
    _ = _ := mul_one _

/-- **`H-off` from exponential decay.** If `∑ o_i² ≤ Q e^{-κ D} S` with a threshold `D ≥ τ R`,
`S ≤ Λ U`, then `∑ o_i² ≤ Co² U / R²` with `Co = 2 √(Q Λ) / (κ τ)`. -/
theorem hoff_of_decay {ι : Type*} (s : Finset ι) (o : ι → ℝ) {Q κ D τ R S Λ U : ℝ}
    (hQ : 0 ≤ Q) (hκ : 0 < κ) (hτ : 0 < τ) (hR : 0 < R) (hS : 0 ≤ S) (hΛ : 0 ≤ Λ)
    (hD : τ * R ≤ D) (hSU : S ≤ Λ * U)
    (ho : ∑ i ∈ s, o i ^ 2 ≤ Q * exp (-(κ * D)) * S) :
    ∑ i ∈ s, o i ^ 2 ≤ (2 * √(Q * Λ) / (κ * τ)) ^ 2 * U / R ^ 2 := by
  have hU : 0 ≤ Λ * U := hS.trans hSU
  have he : exp (-(κ * D)) ≤ exp (-((κ * τ) * R)) :=
    exp_le_exp.2 (by nlinarith)
  have hk := sq_mul_exp_neg_le (mul_pos hκ hτ) hR.le
  have hQΛ : √(Q * Λ) ^ 2 = Q * Λ := Real.sq_sqrt (mul_nonneg hQ hΛ)
  rw [le_div_iff₀ (by positivity)]
  calc (∑ i ∈ s, o i ^ 2) * R ^ 2 ≤ Q * exp (-(κ * D)) * S * R ^ 2 := by gcongr
    _ ≤ Q * exp (-((κ * τ) * R)) * (Λ * U) * R ^ 2 := by gcongr
    _ = Q * (Λ * U) * (R ^ 2 * exp (-((κ * τ) * R))) := by ring
    _ ≤ Q * (Λ * U) * (2 / (κ * τ)) ^ 2 := by gcongr
    _ = (2 * √(Q * Λ) / (κ * τ)) ^ 2 * U := by
        rw [show (2 * √(Q * Λ) / (κ * τ)) ^ 2 = (2 / (κ * τ)) ^ 2 * √(Q * Λ) ^ 2 by ring, hQΛ]
        ring

/-- `wSq` is nonnegative. -/
theorem wSq_nonneg (w : E3 → ℝ) (g : L2) : 0 ≤ wSq w g :=
  integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-- **Rung 4f-B2 headline: `H-off` for the far normal interactions.** Under
`TrueNormalKernelDecay` (rate `κ > 0` in the scattering distance), with far pairs separated by
`D ≥ τ R` and `∑_{j∈s} ‖w j‖² ≤ Λ U`, the box norms `o i = (∫ (1 + π²|ξ|²)|𝓕 v i|²)^{1/2}` of the
far sums `v i = φ_i N_far,i u` satisfy 4f-A's `H-off`:
`∑_{i∈s} o i² ≤ Co² U / R²`, `Co = 2 √(Q Λ) / ((κ/1) τ)`,
`Q = (a₀² + 3a₁²/4) C_W(κ/2)²`, `a₀ = 2(4π/c²)A`, `a₁ = 2(4π/c)A`. `Co` does not depend on `R`,
the boxes or `u`. -/
theorem hoff_far {R κ D τ A c Λ U : ℝ} (hR : 1 ≤ R) (hκ : 0 < κ) (hτ : 0 < τ) (hA : 0 ≤ A)
    (hc : 0 < c)
    (hΛ : 0 ≤ Λ) (hD : τ * R ≤ D)
    (s : Finset Idx) (far : Idx → Idx → Prop) [DecidableRel far]
    (hfar : ∀ i j, far i j → D ≤ dscB (baseOf (4 * R / 3) i) (baseOf (4 * R / 3) j))
    {K : Idx → Idx → E3 → E3 → ℂ} {K' : Idx → Idx → E3 → E3 → (E3 →L[ℝ] ℂ)}
    (hK : TrueNormalKernelDecay R far K K' A κ c) (w : Idx → L2)
    (hSU : ∑ j ∈ s, ‖w j‖ ^ 2 ≤ Λ * U) :
    ∑ i ∈ s, √(wSq (halfWeight 1) (𝓕₂ (farSum s far (farOp hK) w i))) ^ 2 ≤
      (2 * √(((2 * (4 * π / c ^ 2) * A) ^ 2 + 3 * (2 * (4 * π / c) * A) ^ 2 / 4) *
          countConst (κ / 2) ^ 2 * Λ) / (κ * τ)) ^ 2 * U / R ^ 2 := by
  have h := (far_h1_sum_kernel hR hκ hA hc s far hfar hK w).2
  refine hoff_of_decay s (fun i => √(wSq (halfWeight 1) (𝓕₂ (farSum s far (farOp hK) w i))))
    (Q := ((2 * (4 * π / c ^ 2) * A) ^ 2 + 3 * (2 * (4 * π / c) * A) ^ 2 / 4) *
      countConst (κ / 2) ^ 2) (S := ∑ j ∈ s, ‖w j‖ ^ 2)
    (by positivity) hκ hτ (by linarith) (by positivity) hΛ hD hSU ?_
  refine (Finset.sum_le_sum fun i _ => (Real.sq_sqrt (wSq_nonneg _ _)).le).trans (h.trans_eq ?_)
  have he : exp (-(κ * D / 2)) ^ 2 = exp (-(κ * D)) := by
    rw [← exp_nat_mul]; congr 1; push_cast; ring
  rw [mul_pow (countConst (κ / 2)), he]
  ring

/-- **Two far terms** (the commutator `[φ_i, N]_far = φ_i N_far − N_far φ_i` when no output cut
removes the second half): `o ≤ p + q` gives `∑ o² ≤ 2 ∑ p² + 2 ∑ q²`. -/
theorem hoff_add {ι : Type*} (s : Finset ι) {o p q : ι → ℝ} (ho : ∀ i, 0 ≤ o i)
    (hopq : ∀ i, o i ≤ p i + q i) :
    ∑ i ∈ s, o i ^ 2 ≤ 2 * ∑ i ∈ s, p i ^ 2 + 2 * ∑ i ∈ s, q i ^ 2 := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : o i ^ 2 ≤ (p i + q i) ^ 2 := pow_le_pow_left₀ (ho i) (hopq i) 2
  nlinarith [sq_nonneg (p i - q i)]

/-! ## Interface v6: far `:⇔ dsc ≥ τR`, transport in the pair operators, the `1/x` chart -/

/-- **The `1/x` box chart** (interface v6): box `b = (x_b, y_b)` has coordinates
`(1/x - 1/x_b, (y - y_b)/x_b)`. The kernels of `TrueNormalKernelDecay` and of the frozen tails are
stated in it. -/
def invChart (b : ℝ × (Fin 2 → ℝ)) (z : E3) : E3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm
    ![1 / z 0 - 1 / b.1, (z 1 - b.2 0) / b.1, (z 2 - b.2 1) / b.1]

/-- The change from box `b`'s `1/x` chart to box `b'`'s: a translation in `X` and the scaling
`x_b / x_b'` in `Y`. -/
def chartChange (b b' : ℝ × (Fin 2 → ℝ)) (Z : E3) : E3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![Z 0 + (1 / b.1 - 1 / b'.1),
    b.1 / b'.1 * Z 1 + (b.2 0 - b'.2 0) / b'.1, b.1 / b'.1 * Z 2 + (b.2 1 - b'.2 1) / b'.1]

/-- **The map between two boxes' `1/x` charts is exactly affine** (the overlap lemma's
`U⁻¹ m(D) U = m(Lᵀ D)` needs this; with the linearised normal coordinate it fails). -/
theorem invChart_eq_chartChange {b b' : ℝ × (Fin 2 → ℝ)} (hb : b.1 ≠ 0) (hb' : b'.1 ≠ 0)
    (z : E3) : invChart b' z = chartChange b b' (invChart b z) := by
  ext i; fin_cases i <;> simp [invChart, chartChange] <;> field_simp <;> ring

/-- In the `1/x` chart the normal part of the scattering distance is the coordinate difference. -/
theorem abs_inv_sub_eq_chart (b : ℝ × (Fin 2 → ℝ)) (z z' : E3) :
    |1 / z 0 - 1 / z' 0| = |invChart b z 0 - invChart b z' 0| := by
  simp [invChart]

/-- **The `1/x` chart dominates the scattering distance.** For a point `z` of box `b`'s band
(`x_z ≥ x_b/2`) and ANY `z'`: `dsc(z, z') ≤ 5 ‖invChart b z - invChart b z'‖`.
So the chart distance is at least `dsc(z, z')/5` on `supp φ_i × (everything)`. Passing to the
box distance `dsc(i, k)` needs far pairs (`farτ`, `τR` above the box size): for touching pairs
`dsc(z, z')` can be `0` while `dsc(i, k) ≈ 4R`, so no `θ · dsc(i, k)` bound holds there. -/
theorem dsc_le_chart {b : ℝ × (Fin 2 → ℝ)} (hb : 0 < b.1) {z z' : E3} (hz : b.1 / 2 ≤ z 0) :
    WhitneyBoxSchur3D.dsc z z' ≤ 5 * ‖invChart b z - invChart b z'‖ := by
  set v := invChart b z - invChart b z'
  have hc : ∀ k : Fin 3, |v k| ≤ ‖v‖ := fun k => by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v k
  have h0 : |1 / z 0 - 1 / z' 0| = |v 0| := by simp [v, invChart]
  have h1 : |z 1 - z' 1| = b.1 * |v 1| := by
    simp only [v, invChart, PiLp.sub_apply, Fin.isValue, one_div,
      PiLp.continuousLinearEquiv_symm_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [← sub_div, abs_div, abs_of_pos hb]; field_simp; ring_nf
  have h2 : |z 2 - z' 2| = b.1 * |v 2| := by
    simp only [v, invChart, PiLp.sub_apply, Fin.isValue, one_div,
      PiLp.continuousLinearEquiv_symm_apply, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    rw [← sub_div, abs_div, abs_of_pos hb]; field_simp; ring_nf
  have hm : b.1 / 2 ≤ max (z 0) (z' 0) := hz.trans (le_max_left _ _)
  have hm0 : 0 < max (z 0) (z' 0) := (half_pos hb).trans_le hm
  unfold WhitneyBoxSchur3D.dsc
  rw [h0, h1, h2]
  have hq : (b.1 * |v 1| + b.1 * |v 2|) / max (z 0) (z' 0) ≤ 2 * (|v 1| + |v 2|) := by
    rw [div_le_iff₀ hm0]; nlinarith [abs_nonneg (v 1), abs_nonneg (v 2)]
  linarith [hc 0, hc 1, hc 2]

/-- The far relation of interface v6: `dsc(i, j) ≥ τ R`. -/
def farτ (R τ : ℝ) (i j : Idx) : Prop := τ * R ≤ dscB (baseOf (4 * R / 3) i) (baseOf (4 * R / 3) j)

instance (R τ : ℝ) : DecidableRel (farτ R τ) := fun _ _ => Classical.propDecidable _

/-- `wK R κ i j · e^{p · dsc(i,j)} = wK R (κ - p) i j`. -/
theorem wK_mul_exp (R κ p : ℝ) (i j : Idx) :
    wK R κ i j * exp (p * dscB (baseOf (4 * R / 3) i) (baseOf (4 * R / 3) j)) =
      wK R (κ - p) i j := by
  rw [wK, wK, ← exp_add]; ring_nf

/-- The pair operators with transport (interface v6): `w j` stays in box `j`'s chart, `J i j`
moves it to box `i`'s, and the kernel operator of `TrueNormalKernelDecay` acts there. -/
def farOpJ {R : ℝ} {far : Idx → Idx → Prop} [DecidableRel far] {K : Idx → Idx → E3 → E3 → ℂ}
    {K' : Idx → Idx → E3 → E3 → (E3 →L[ℝ] ℂ)} {A κ c : ℝ}
    (hK : TrueNormalKernelDecay R far K K' A κ c) (J : Idx → Idx → L2 →L[ℂ] L2) (i j : Idx) :
    L2 →L[ℂ] L2 :=
  if h : far i j then (hK i j h).op.comp (J i j) else 0

/-- **Rung 4f-B2 headline, interface v6.** Far means `dsc(i, j) ≥ τ R` (`farτ`). The pieces `w j`
stay in their own box charts, so `∑ ‖w j‖² ≤ Λ U` with `Λ` the local C3 ratio; the chart change
`J i j` (box `j` → box `i`) costs at most `e^{p · dsc(i,j)}`, which lowers the rate to `κ - p > 0`.
With the true normal kernel in the `1/x` chart of box `i` (`TrueNormalKernelDecay`, `A` free of
`R`): `∑_{i∈s} o i² ≤ Co² U / R²`, `Co = 2 √(Q Λ) / ((κ - p) τ)`,
`Q = (a₀² + 3a₁²/4) C_W((κ - p)/2)²`, `a₀ = 2(4π/c²)A`, `a₁ = 2(4π/c)A`. -/
theorem hoff_far_tau {R κ p τ A c Λ U : ℝ} (hR : 1 ≤ R) (hκp : p < κ) (hτ : 0 < τ)
    (hA : 0 ≤ A) (hc : 0 < c) (hΛ : 0 ≤ Λ) (s : Finset Idx)
    {K : Idx → Idx → E3 → E3 → ℂ} {K' : Idx → Idx → E3 → E3 → (E3 →L[ℝ] ℂ)}
    (hK : TrueNormalKernelDecay R (farτ R τ) K K' A κ c) (J : Idx → Idx → L2 →L[ℂ] L2)
    (hJ : ∀ i j w, ‖J i j w‖ ≤ exp (p * dscB (baseOf (4 * R / 3) i) (baseOf (4 * R / 3) j)) * ‖w‖)
    (w : Idx → L2) (hSU : ∑ j ∈ s, ‖w j‖ ^ 2 ≤ Λ * U) :
    ∑ i ∈ s, √(wSq (halfWeight 1) (𝓕₂ (farSum s (farτ R τ) (farOpJ hK J) w i))) ^ 2 ≤
      (2 * √(((2 * (4 * π / c ^ 2) * A) ^ 2 + 3 * (2 * (4 * π / c) * A) ^ 2 / 4) *
          countConst ((κ - p) / 2) ^ 2 * Λ) / ((κ - p) * τ)) ^ 2 * U / R ^ 2 := by
  have hκ' : 0 < κ - p := by linarith
  have hJe : ∀ i j w, ‖J i j w‖ ≤ exp (p * dscB (baseOf (4 * R / 3) i) (baseOf (4 * R / 3) j)) *
      ‖w‖ := hJ
  have h := (far_h1_sum hR hκ' (a₀ := 2 * (4 * π / c ^ 2) * A) (a₁ := 2 * (4 * π / c) * A)
    (by positivity) (by positivity) s (farτ R τ) (D := τ * R) (fun i j h => h)
    (farOpJ hK J) w (fun i j h u => ?_) (fun i j h m u ψ => ?_)).2
  · refine hoff_of_decay s
      (fun i => √(wSq (halfWeight 1) (𝓕₂ (farSum s (farτ R τ) (farOpJ hK J) w i))))
      (Q := ((2 * (4 * π / c ^ 2) * A) ^ 2 + 3 * (2 * (4 * π / c) * A) ^ 2 / 4) *
        countConst ((κ - p) / 2) ^ 2) (D := τ * R) (S := ∑ j ∈ s, ‖w j‖ ^ 2)
      (by positivity) hκ' hτ (by linarith) (by positivity) hΛ le_rfl hSU ?_
    refine (Finset.sum_le_sum fun i _ => (Real.sq_sqrt (wSq_nonneg _ _)).le).trans (h.trans_eq ?_)
    have he : exp (-((κ - p) * (τ * R) / 2)) ^ 2 = exp (-((κ - p) * (τ * R))) := by
      rw [← exp_nat_mul]; congr 1; push_cast; ring
    rw [mul_pow (countConst ((κ - p) / 2)), he]
    ring
  · simp only [farOpJ, h, ↓reduceDIte, ContinuousLinearMap.comp_apply]
    have hd := wK_mul_exp R κ p i j
    calc _ ≤ 2 * (4 * π / c ^ 2) * (A * wK R κ i j) * ‖J i j u‖ := (hK i j h).norm_op_le _
      _ ≤ 2 * (4 * π / c ^ 2) * (A * wK R κ i j) *
          (exp (p * dscB (baseOf (4 * R / 3) i) (baseOf (4 * R / 3) j)) * ‖u‖) := by
          have := (wK_pos R κ i j).le; gcongr; exact hJe i j u
      _ = _ := by rw [← hd]; ring
  · simp only [farOpJ, h, ↓reduceDIte, ContinuousLinearMap.comp_apply]
    have hd := wK_mul_exp R κ p i j
    calc _ ≤ 2 * (4 * π / c) * (A * wK R κ i j) * ‖ej m‖ * ‖J i j u‖ * ‖ψ.toLp 2 volume‖ :=
          (hK i j h).weak_bound (ej m) (J i j u) ψ
      _ ≤ 2 * (4 * π / c) * (A * wK R κ i j) * ‖ej m‖ *
          (exp (p * dscB (baseOf (4 * R / 3) i) (baseOf (4 * R / 3) j)) * ‖u‖) *
            ‖ψ.toLp 2 volume‖ := by
          have := (wK_pos R κ i j).le; gcongr; exact hJe i j u
      _ = _ := by rw [show ‖ej m‖ = 1 by simp [ej], ← hd]; ring

/-! ## Far pairs: pointwise distance is a fixed fraction of the box distance -/

open MathlibExt.Analysis.Scattering.ScatBoxPartition3D (scatBox) in
/-- `|1/x - 1/x_b| ≤ 2r` on `scatBox b r` within the band `x ≥ x_b/2`. -/
theorem abs_inv_sub_base_le {b : ℝ × (Fin 2 → ℝ)} {r : ℝ} (hb : 0 < b.1) {z : E3}
    (hz : z ∈ scatBox b r) (hband : b.1 / 2 ≤ z 0) : |1 / z 0 - 1 / b.1| ≤ 2 * r := by
  have hz0 : 0 < z 0 := (half_pos hb).trans_le hband
  have hr : 0 ≤ r := by
    have := (abs_nonneg _).trans hz.1; exact nonneg_of_mul_nonneg_left this (by positivity)
  rw [div_sub_div _ _ hz0.ne' hb.ne', one_mul, mul_one, abs_div, abs_of_pos (mul_pos hz0 hb),
    abs_sub_comm, div_le_iff₀ (mul_pos hz0 hb)]
  calc |z 0 - b.1| ≤ r * b.1 ^ 2 := hz.1
    _ = r * b.1 * b.1 := by ring
    _ ≤ r * (2 * z 0) * b.1 := by gcongr; linarith
    _ = 2 * r * (z 0 * b.1) := by ring

open MathlibExt.Analysis.Scattering.ScatBoxPartition3D (scatBox) in
/-- **Quasi-triangle step.** For `z ∈ scatBox b r` and `z' ∈ scatBox b' r`, both in their bands
(`x_b/2 ≤ x_z ≤ 2x_b`, likewise `z'`): `dsc(z, z') ≥ dsc(b, b')/2 - 6r`. Stated for any two
boxes of the `scatBox` family, so it serves the frozen tail and the true-kernel decay alike. -/
theorem dsc_ge_half_dscB {b b' : ℝ × (Fin 2 → ℝ)} {r : ℝ} (hb : 0 < b.1) (hb' : 0 < b'.1)
    {z z' : E3} (hz : z ∈ scatBox b r) (hz' : z' ∈ scatBox b' r)
    (hband : b.1 / 2 ≤ z 0 ∧ z 0 ≤ 2 * b.1) (hband' : b'.1 / 2 ≤ z' 0 ∧ z' 0 ≤ 2 * b'.1) :
    dscB b b' / 2 - 6 * r ≤ WhitneyBoxSchur3D.dsc z z' := by
  have hz0 : 0 < z 0 := (half_pos hb).trans_le hband.1
  have hz0' : 0 < z' 0 := (half_pos hb').trans_le hband'.1
  have hr : 0 ≤ r := by
    have := (abs_nonneg _).trans hz.2.1; exact nonneg_of_mul_nonneg_left this hb
  -- normal part
  have hN := abs_inv_sub_base_le hb hz hband.1
  have hN' := abs_inv_sub_base_le hb' hz' hband'.1
  have hNb : |1 / b.1 - 1 / b'.1| - 4 * r ≤ |1 / z 0 - 1 / z' 0| := by
    have := abs_sub_le (1 / b.1) (1 / z 0) (1 / b'.1)
    have := abs_sub_le (1 / z 0) (1 / z' 0) (1 / b'.1)
    linarith [abs_sub_comm (1 / z 0) (1 / b.1)]
  -- tangential part
  set M := max b.1 b'.1
  set m := max (z 0) (z' 0)
  have hM : 0 < M := lt_max_of_lt_left hb
  have hm : 0 < m := lt_max_of_lt_left hz0
  have hmM : m ≤ 2 * M := max_le (hband.2.trans (by gcongr; exact le_max_left _ _))
    (hband'.2.trans (by gcongr; exact le_max_right _ _))
  set Tb := |b.2 0 - b'.2 0| + |b.2 1 - b'.2 1|
  set Ty := |z 1 - z' 1| + |z 2 - z' 2|
  have hTy0 : 0 ≤ Ty := by positivity
  have hTy : Tb - 4 * r * M ≤ Ty := by
    have e1 := abs_sub_le (b.2 0) (z 1) (b'.2 0)
    have e2 := abs_sub_le (z 1) (z' 1) (b'.2 0)
    have e3 := abs_sub_le (b.2 1) (z 2) (b'.2 1)
    have e4 := abs_sub_le (z 2) (z' 2) (b'.2 1)
    have f1 : |b.2 0 - z 1| ≤ r * M := by
      rw [abs_sub_comm]; exact hz.2.1.trans (by gcongr; exact le_max_left _ _)
    have f2 : |z' 1 - b'.2 0| ≤ r * M := hz'.2.1.trans (by gcongr; exact le_max_right _ _)
    have f3 : |b.2 1 - z 2| ≤ r * M := by
      rw [abs_sub_comm]; exact hz.2.2.trans (by gcongr; exact le_max_left _ _)
    have f4 : |z' 2 - b'.2 1| ≤ r * M := hz'.2.2.trans (by gcongr; exact le_max_right _ _)
    simp only [Tb, Ty]; linarith
  have hT : Tb / M / 2 - 2 * r ≤ Ty / m := by
    have h1 : Ty / (2 * M) ≤ Ty / m := div_le_div_of_nonneg_left hTy0 hm hmM
    have h2 : (Tb - 4 * r * M) / (2 * M) ≤ Ty / (2 * M) := by gcongr
    have h3 : (Tb - 4 * r * M) / (2 * M) = Tb / M / 2 - 2 * r := by field_simp; ring
    linarith
  have hN0 : 0 ≤ |1 / b.1 - 1 / b'.1| := abs_nonneg _
  unfold WhitneyBoxSchur3D.dsc dscB
  linarith

open MathlibExt.Analysis.Scattering.ScatBoxPartition3D (scatBox) in
/-- **Far pairs, point level.** If moreover `dsc(b, b') ≥ 24 r`, then `dsc(z, z') ≥ dsc(b, b')/4`,
and the `1/x` chart distance of box `b` is `≥ dsc(b, b')/20`. -/
theorem chart_ge_dscB_of_far {b b' : ℝ × (Fin 2 → ℝ)} {r : ℝ} (hb : 0 < b.1) (hb' : 0 < b'.1)
    {z z' : E3} (hz : z ∈ scatBox b r) (hz' : z' ∈ scatBox b' r)
    (hband : b.1 / 2 ≤ z 0 ∧ z 0 ≤ 2 * b.1) (hband' : b'.1 / 2 ≤ z' 0 ∧ z' 0 ≤ 2 * b'.1)
    (hfar : 24 * r ≤ dscB b b') :
    dscB b b' / 4 ≤ WhitneyBoxSchur3D.dsc z z' ∧
      dscB b b' / 20 ≤ ‖invChart b z - invChart b z'‖ := by
  have h := dsc_ge_half_dscB hb hb' hz hz' hband hband'
  have h4 : dscB b b' / 4 ≤ WhitneyBoxSchur3D.dsc z z' := by linarith
  exact ⟨h4, by linarith [dsc_le_chart hb hband.1 (z' := z')]⟩

open MathlibExt.Analysis.Scattering.ScatBoxPartition3D (phiOf scatBox_subset_band
  tsupport_boxFun_subset three_le_idx xk_pos) in
/-- **4a's boxes.** At scale `R` (`L = 4R/3`), for boxes `j, k` with `dsc(j, k) ≥ 48 R` (`farτ`
with `τ = 48`), `z ∈ tsupport φ_j` and `z' ∈ tsupport φ_k`: `dsc(z, z') ≥ dsc(j, k)/4` and the
`1/x` chart distance of box `j` is `≥ dsc(j, k)/20`. -/
theorem chart_ge_dscB_phiOf {R : ℝ} (hR : 0 < R) {j k : Idx}
    (hfar : farτ R 48 j k) {z z' : E3} (hz : z ∈ tsupport (phiOf (4 * R / 3) j))
    (hz' : z' ∈ tsupport (phiOf (4 * R / 3) k)) :
    dscB (baseOf (4 * R / 3) j) (baseOf (4 * R / 3) k) / 4 ≤ WhitneyBoxSchur3D.dsc z z' ∧
      dscB (baseOf (4 * R / 3) j) (baseOf (4 * R / 3) k) / 20 ≤
        ‖invChart (baseOf (4 * R / 3) j) z - invChart (baseOf (4 * R / 3) j) z'‖ := by
  have hL : 0 < 4 * R / 3 := by positivity
  have hj := tsupport_boxFun_subset hL (three_le_idx j) j.2.1 j.2.2 hz
  have hk := tsupport_boxFun_subset hL (three_le_idx k) k.2.1 k.2.2 hz'
  refine chart_ge_dscB_of_far (xk_pos hL (three_le_idx j)) (xk_pos hL (three_le_idx k)) hj hk
    (scatBox_subset_band hL (three_le_idx j) _ _ hj)
    (scatBox_subset_band hL (three_le_idx k) _ _ hk)
    ?_
  have : 24 * (3 * (4 * R / 3) / 2) = 48 * R := by ring
  rw [this]; exact hfar

/-- **Reverse chart comparison** (for the true kernel, REVIEW_1704 re-review). For `z` in box
`b`'s band (`x_b/2 ≤ x_z ≤ 2x_b`), any `z'`, and tangential separation
`|Δy|₁ ≤ D_Y`: `‖invChart b z - invChart b z'‖ ≤ (4 + 4 D_Y) · dsc(z, z')`. (If `x_{z'} ≤ 4x_b` the
tangential parts compare with factor `4`; otherwise `|Δ(1/x)| ≥ 1/(4x_b)` pays for `|Δy|₁/x_b`.) -/
theorem chart_le_dsc {b : ℝ × (Fin 2 → ℝ)} (hb : 0 < b.1) {z z' : E3} {DY : ℝ}
    (hband : b.1 / 2 ≤ z 0 ∧ z 0 ≤ 2 * b.1)
    (hDY : |z 1 - z' 1| + |z 2 - z' 2| ≤ DY) :
    ‖invChart b z - invChart b z'‖ ≤ (4 + 4 * DY) * WhitneyBoxSchur3D.dsc z z' := by
  have hz0 : 0 < z 0 := (half_pos hb).trans_le hband.1
  set v := invChart b z - invChart b z'
  have hDY0 : 0 ≤ DY := (by positivity : (0 : ℝ) ≤ |z 1 - z' 1| + |z 2 - z' 2|).trans hDY
  have h0 : |v 0| = |1 / z 0 - 1 / z' 0| := by simp [v, invChart]
  have h1 : |v 1| = |z 1 - z' 1| / b.1 := by
    simp only [v, invChart, PiLp.sub_apply, Fin.isValue, one_div,
      PiLp.continuousLinearEquiv_symm_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [← sub_div, abs_div, abs_of_pos hb]; ring_nf
  have h2 : |v 2| = |z 2 - z' 2| / b.1 := by
    simp only [v, invChart, PiLp.sub_apply, Fin.isValue, one_div,
      PiLp.continuousLinearEquiv_symm_apply, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    rw [← sub_div, abs_div, abs_of_pos hb]; ring_nf
  -- `‖v‖ ≤ |v 0| + |v 1| + |v 2|`
  have hv : ‖v‖ ≤ |v 0| + |v 1| + |v 2| := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    nlinarith [abs_nonneg (v 0), abs_nonneg (v 1), abs_nonneg (v 2),
      mul_nonneg (abs_nonneg (v 0)) (abs_nonneg (v 1)),
      mul_nonneg (abs_nonneg (v 0)) (abs_nonneg (v 2)),
      mul_nonneg (abs_nonneg (v 1)) (abs_nonneg (v 2)), sq_abs (v 0), sq_abs (v 1), sq_abs (v 2)]
  set N := |1 / z 0 - 1 / z' 0|
  set T := |z 1 - z' 1| + |z 2 - z' 2|
  set m := max (z 0) (z' 0)
  have hm : 0 < m := lt_max_of_lt_left hz0
  have hT0 : 0 ≤ T := by positivity
  have hd : WhitneyBoxSchur3D.dsc z z' = N + T / m := rfl
  have hvN : ‖v‖ ≤ N + T / b.1 := by rw [h0, h1, h2] at hv; rw [add_div]; linarith
  have hN0 : 0 ≤ N := abs_nonneg _
  have hTm : 0 ≤ T / m := div_nonneg hT0 hm.le
  rcases le_or_gt (z' 0) (4 * b.1) with hx | hx
  · -- comparable heights: `m ≤ 4 x_b`
    have hm4 : m ≤ 4 * b.1 := max_le (by linarith [hband.2]) hx
    have : T / b.1 ≤ 4 * (T / m) := by
      have e := div_le_div_of_nonneg_left (by positivity : 0 ≤ 4 * T) hm hm4
      calc T / b.1 = 4 * T / (4 * b.1) := by field_simp
        _ ≤ 4 * T / m := e
        _ = 4 * (T / m) := mul_div_assoc _ _ _
    rw [hd]; nlinarith
  · -- `z'` much higher: the normal part pays for the tangential one
    have hN : 1 / (4 * b.1) ≤ N := by
      have e1 : 1 / (2 * b.1) ≤ 1 / z 0 := one_div_le_one_div_of_le hz0 hband.2
      have e2 : 1 / z' 0 ≤ 1 / (4 * b.1) := one_div_le_one_div_of_le (by positivity) hx.le
      have e3 : 1 / (4 * b.1) = 1 / (2 * b.1) - 1 / (4 * b.1) := by field_simp; ring
      exact (le_abs_self _).trans' (by linarith)
    have hTb : T / b.1 ≤ 4 * DY * N := by
      rw [div_le_iff₀ hb]
      have : 1 ≤ 4 * b.1 * N := by
        rw [div_le_iff₀ (by positivity)] at hN; linarith
      nlinarith
    rw [hd]; nlinarith

/-! ## Interface v6: the near weight ratio on the collar -/

/-- **Near points in the `1/x` coordinate.** If `|1/x_z - 1/x_j| ≤ D` and `D x_j ≤ η < 1`, then
`x_j/(1+η) ≤ x_z ≤ x_j/(1-η)`. (On the collar support `x_j ≤ δ₀`, a near box has
`D = L + τR` with `L = 4R/3` its half height in `1/x`, so `η ≤ (4/3 + τ) R δ₀` is small.) -/
theorem x_mem_near {xj xz D η : ℝ} (hxj : 0 < xj) (hxz : 0 < xz) (hD : |1 / xz - 1 / xj| ≤ D)
    (hη : D * xj ≤ η) (hη1 : η < 1) :
    xj / (1 + η) ≤ xz ∧ xz ≤ xj / (1 - η) := by
  obtain ⟨h1, h2⟩ := abs_le.1 hD
  have hD0 : 0 ≤ D := (abs_nonneg _).trans hD
  have hη0 : 0 ≤ η := (mul_nonneg hD0 hxj.le).trans hη
  have e1 : 1 / xz ≤ (1 + η) / xj := by
    rw [add_div, div_eq_mul_inv]; rw [div_eq_mul_inv] at h2
    have : D ≤ η / xj := by rw [le_div_iff₀ hxj]; exact hη
    linarith [show (1 : ℝ) * xj⁻¹ = 1 / xj by ring]
  have e2 : (1 - η) / xj ≤ 1 / xz := by
    rw [sub_div]
    have : D ≤ η / xj := by rw [le_div_iff₀ hxj]; exact hη
    linarith
  constructor
  · rw [div_le_iff₀ (by linarith)]
    rw [div_le_div_iff₀ hxz hxj] at e1; linarith
  · rw [le_div_iff₀ (by linarith)]
    rw [div_le_div_iff₀ hxj hxz] at e2; linarith

/-- **The near weight ratio.** If `x_w` (a point of box `j`) and `x_z` (a point of a near box) both
satisfy `x_j/(1+η) ≤ · ≤ x_j/(1-η)`, `0 ≤ η < 1`, then `x_w^e ≤ ((1+η)/(1-η))^{|e|} x_z^e`. So the
neighbour ratio `Λ' = ((1+η)/(1-η))^{|2r-4|} = 1 + O(η)` on the collar. -/
theorem rpow_le_near {xj xw xz η e : ℝ} (hxj : 0 < xj) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hw : xj / (1 + η) ≤ xw ∧ xw ≤ xj / (1 - η)) (hz : xj / (1 + η) ≤ xz ∧ xz ≤ xj / (1 - η)) :
    xw ^ e ≤ ((1 + η) / (1 - η)) ^ |e| * xz ^ e := by
  have h1η : 0 < 1 - η := by linarith
  have h1η' : 0 < 1 + η := by linarith
  have hxw : 0 < xw := (div_pos hxj h1η').trans_le hw.1
  have hxz : 0 < xz := (div_pos hxj h1η').trans_le hz.1
  set q := (1 + η) / (1 - η)
  have hq1 : 1 ≤ q := by rw [le_div_iff₀ h1η]; linarith
  -- `xw / xz ∈ [1/q, q]`
  have ht1 : xw / xz ≤ q := by
    rw [div_le_iff₀ hxz]
    calc xw ≤ xj / (1 - η) := hw.2
      _ = q * (xj / (1 + η)) := by simp only [q]; field_simp
      _ ≤ q * xz := by gcongr; exact hz.1
  have ht2 : xz / xw ≤ q := by
    rw [div_le_iff₀ hxw]
    calc xz ≤ xj / (1 - η) := hz.2
      _ = q * (xj / (1 + η)) := by simp only [q]; field_simp
      _ ≤ q * xw := by gcongr; exact hw.1
  have hratio : (xw / xz) ^ e ≤ q ^ |e| := by
    rcases le_total 0 e with he | he
    · rw [abs_of_nonneg he]; exact Real.rpow_le_rpow (by positivity) ht1 he
    · rw [abs_of_nonpos he, show xw / xz = (xz / xw)⁻¹ by rw [inv_div],
        Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
      exact Real.rpow_le_rpow (by positivity) ht2 (by linarith)
  rw [Real.div_rpow hxw.le hxz.le, div_le_iff₀ (Real.rpow_pos_of_pos hxz _)] at hratio
  exact hratio

/-- **Near weight ratio for `μ_r`** (interface v6, H-ovl on the collar). With `x` the chart's
boundary coordinate: if `w` lies in box `j` and `z` in a box near `j`, both within `D` of `1/x_j`
in `1/x` (`D = L + τR`), and `D x_j ≤ η < 1`, then
`x_w^{2r-4} ≤ ((1+η)/(1-η))^{|2r-4|} · x_z^{2r-4}`. -/
theorem weight_le_near (ch : MathlibExt.Analysis.Scattering.ScatTensorDefs3D.ScatChart) (r : ℝ)
    {xj D η : ℝ} (hxj : 0 < xj) (hη1 : η < 1)
    (hη : D * xj ≤ η) {w z : E3} (hw0 : 0 < ch.x w) (hz0 : 0 < ch.x z)
    (hw : |1 / ch.x w - 1 / xj| ≤ D) (hz : |1 / ch.x z - 1 / xj| ≤ D) :
    ch.weight r w ≤ ((1 + η) / (1 - η)) ^ |2 * r - 4| * ch.weight r z := by
  have hD0 : 0 ≤ D := (abs_nonneg _).trans hw
  have hη0 : 0 ≤ η := (mul_nonneg hD0 hxj.le).trans hη
  exact rpow_le_near hxj hη0 hη1 (x_mem_near hxj hw0 hw hη hη1) (x_mem_near hxj hz0 hz hη hη1)

/-- The `1/x` distance from a near box: `|1/x_z - 1/x_j| ≤ h + d` when `z` is within `h` of the
near box's `1/x_{j'}` and `|1/x_{j'} - 1/x_j| ≤ d` (the normal part of `dsc(j, j') ≤ τR`). -/
theorem abs_inv_near_le {xz xj xj' h d : ℝ} (hz : |1 / xz - 1 / xj'| ≤ h)
    (hj : |1 / xj' - 1 / xj| ≤ d) : |1 / xz - 1 / xj| ≤ h + d :=
  (abs_sub_le _ _ _).trans (add_le_add hz hj)

/-- **Control: the ratio is not uniform without the collar condition.** For any bound `Λ'`, a near
point with `D x_j` close to `1` (a row reaching down towards `k = 3`, off the collar support) beats
it: `x_j / x_z = 1 + D x_j` is unbounded as `D x_j → ∞`, so `η < 1` is load-bearing. -/
theorem near_ratio_unbounded (Λ' : ℝ) : ∃ xj xz D : ℝ, 0 < xj ∧ 0 < xz ∧
    |1 / xz - 1 / xj| ≤ D ∧ Λ' < xj / xz := by
  refine ⟨1, 1 / (|Λ'| + 2), |Λ'| + 1, one_pos, by positivity, ?_, ?_⟩
  · rw [one_div_one_div, div_one, abs_le]
    constructor <;> linarith [abs_nonneg Λ']
  · rw [one_div_one_div]
    linarith [le_abs_self Λ']

/-! ## Control -/

/-- **Control: without decay in `R` there is no `H-off`.** A far bound `Q E S` with a factor `E`
that does not decay in `R` (rate `κ = 0`, or a threshold `D` that does not grow with `R`, so
`E = e^{-κD}` is a fixed positive number) never has the shape `Co² S / R²`: for every `Co` some
`R ≥ 1` violates it. -/
theorem hoff_fails_without_decay {Q E S : ℝ} (hQ : 0 < Q) (hE : 0 < E) (hS : 0 < S) (Co : ℝ) :
    ∃ R : ℝ, 1 ≤ R ∧ ¬ (Q * E * S ≤ Co ^ 2 * S / R ^ 2) := by
  have hQE : 0 < Q * E := mul_pos hQ hE
  have hR1 : 1 ≤ Co ^ 2 / (Q * E) + 1 := by
    have := div_nonneg (sq_nonneg Co) hQE.le; linarith
  refine ⟨Co ^ 2 / (Q * E) + 1, hR1, fun h => ?_⟩
  set R := Co ^ 2 / (Q * E) + 1
  have hR : 0 < R := by linarith
  rw [le_div_iff₀ (by positivity)] at h
  have hRR : R ≤ R ^ 2 := by nlinarith
  have hlt : Co ^ 2 < Q * E * R := by
    have : Co ^ 2 / (Q * E) < R := by linarith
    rwa [div_lt_iff₀ hQE, mul_comm] at this
  have : Q * E * S * R ^ 2 > Co ^ 2 * S := by
    have : Co ^ 2 * S < Q * E * R * S := mul_lt_mul_of_pos_right hlt hS
    nlinarith [mul_le_mul_of_nonneg_left hRR (mul_nonneg hQE.le hS.le)]
  linarith

end MathlibExt.Analysis.Scattering.FarInteractions3D
