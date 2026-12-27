/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.QuasiTensorPropF3D
public import MathlibExt.Analysis.Scattering.QuadGradUnique3D

/-!
# Uniqueness of small solutions and the Green identity (rung R2)

For the divergence-form equation `Δu + ∇·F_P(u) = 0`, `F_P(u)ᵢ = Σₖ Σⱼ u^(k+1) (Aₖ)ᵢⱼ ∂ⱼu`:

* `isSmallSolT_unique`: energy uniqueness of small solutions under
  `C_W |M| (ρ₀ + r₀)(15 + 27π²) < 1` and `ρ₀ + r₀ ≤ 1/2`, independent of `N`
  (both hold for `ρ₀, r₀ ≤ uniqRadT M`, explicit in `M`).
  Integration by parts moves the divergence onto `w = u − u′`, and
  `|F(u) − F(u′)| ≤ C_W|M| m (18|w| + 2Σ|∂ⱼw|)` by finite geometric sums.
* `existsUnique_smallSolT`: with `exists_isSmallSolT_C4`, the Neumann map is well defined.
* `tDataClose_of_neumannClose`: δ-close Neumann maps (`TNeumannClose`, one pair of small
  solutions per datum) bound every pair of small solutions.
* `lemmaGT` (Lemma G′): for small solutions with the same data and harmonic `v₀`,
  `∫_Q Σᵢ (F_P(u) − F_{P′}(u′))ᵢ ∂ᵢv₀ = Σᵢ (∫_{xᵢ=π} − ∫_{xᵢ=0}) ∂ᵢ(u − u′) v₀`.
  The flux vanishes on `∂Q` because the coefficients are supported in the interior cube `K`.

The equation-free tools (pointwise bounds from the sine series, Poincaré, integration by parts,
Green on the cube) are #1419's, reused verbatim.
-/

@[expose] public section

noncomputable section

open Set Real Filter Topology MeasureTheory

namespace MathlibExt.Analysis.Scattering.QuasiTensorForward3D

open MathlibExt.Analysis.Scattering.QuadGradForward3D
open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.QuasiTensorStability3D

/-! ### Norms of the data and of the solutions -/

lemma c3Le_of_c4Le {v : R3 → ℝ} {ρ : ℝ} (h : C4Le v ρ) : C3Le v ρ :=
  fun x hx n hn => h x hx n (hn.trans (by norm_num))

lemma c4Le_mono {v : R3 → ℝ} {ρ ρ' : ℝ} (h : C4Le v ρ) (hle : ρ ≤ ρ') : C4Le v ρ' :=
  fun x hx n hn => (h x hx n hn).trans hle

lemma kNorm_le_weight (k : Z3) : kNorm k ≤ (1 + k1Norm k) * k1Norm k := by
  have h1 : kNorm k ≤ k1 k := kn_le_k1 k
  have h0 := k1_nonneg k
  have e : k1Norm k = k1 k := rfl
  rw [e]; nlinarith

/-- `‖w‖_X ≤ ‖w‖_{X₂}`. -/
lemma xNormLe_of_x2NormLe {w : R3 → ℝ} {r : ℝ} (h : X2NormLe w r) : XNormLe w r := by
  have hle : ∀ k, kNorm k * |sineCoeff w k| ≤ (1 + k1Norm k) * k1Norm k * |sineCoeff w k| :=
    fun k => mul_le_mul_of_nonneg_right (kNorm_le_weight k) (abs_nonneg _)
  have hs : Summable fun k => kNorm k * |sineCoeff w k| :=
    h.1.of_nonneg_of_le (fun k => mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) hle
  exact ⟨hs, (hs.tsum_le_tsum hle h.1).trans h.2⟩

/-- A small solution and its gradient are bounded by `ρ₀ + r₀` in `Q`. -/
theorem small_solT_bounds {N : ℕ} {P : TCoeff N} {ρ₀ r₀ : ℝ} {v u : R3 → ℝ}
    (hv : IsHarmData v) (hvρ : C4Le v ρ₀) (hu : IsSmallSolT P r₀ v u) {x : R3}
    (hx : x ∈ cubeQ) : |u x| ≤ ρ₀ + r₀ ∧ ∀ i, |pdW i u x| ≤ ρ₀ + r₀ := by
  set z : R3 → ℝ := fun y => u y - v y
  have hzc : ContinuousOn z cubeQc := hu.1.continuousOn.sub hv.1.continuous.continuousOn
  have hzb : ∀ y ∈ cubeQc \ cubeQ, z y = 0 := fun y hy => by simp [z, hu.2.2.1 y hy]
  have hX := xNormLe_of_x2NormLe hu.2.2.2
  have hv3 := c3Le_of_c4Le hvρ
  have hxc := cubeQ_subset_cubeQc hx
  refine ⟨?_, fun i => ?_⟩
  · have h1 := abs_le_of_C3Le hv3 hxc
    have h2 := abs_le_of_xNormLe hzc hzb hX hxc
    have : u x = v x + z x := by simp [z]
    rw [this]; exact (abs_add_le _ _).trans (add_le_add h1 h2)
  · have hdu : DifferentiableAt ℝ u x :=
      (hu.1.contDiffAt (cubeQc_mem_nhds hx)).differentiableAt (by norm_num)
    have hdv : DifferentiableAt ℝ v x := hv.1.differentiable (by norm_num) x
    have h1 := abs_pd_le_of_C3Le hv3 hxc i
    have h2 := abs_pd_le_of_xNormLe hzc hzb hX hx i
    have e : pd i z x = pd i u x - pd i v x := by
      simp only [pd, z]; rw [fderiv_fun_sub hdu hdv]; rfl
    have : pdW i u x = pd i v x + pd i z x := by rw [pdW_eq_pd _ _ hx, e]; ring
    rw [this]; exact (abs_add_le _ _).trans (add_le_add h1 h2)

lemma abs_entryT_le {a M : ℝ} (ha : 0 < a) {f : R3 → ℝ} (hf : TEntryOK a M f) (x : R3) :
    |f x| ≤ CW * |M| :=
  abs_entry_le ha ⟨hf.1.of_le (by norm_num), hf.2.1, hf.2.2.1⟩ x

/-! ### Regularity of the flux -/

lemma contDiffOn_tFlux {N : ℕ} {P : TCoeff N} (hP : ∀ k i j, ContDiff ℝ 1 (P k i j))
    {u : R3 → ℝ} (hu : ContDiffOn ℝ 2 u cubeQc) (i : Fin 3) :
    ContDiffOn ℝ 1 (tFlux P u i) cubeQc := by
  unfold tFlux
  refine ContDiffOn.sum fun k _ => ContDiffOn.sum fun j _ => ?_
  exact (((hu.of_le (by norm_num)).pow _).mul (hP k i j).contDiffOn).mul
    (contDiffOn_pdW (n := 1) hu j)

lemma pdW_sub_of_mem {f g : R3 → ℝ} {x : R3} (hx : x ∈ cubeQ) (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    pdW i (fun y => f y - g y) x = pdW i f x - pdW i g x := by
  rw [pdW_eq_pd _ _ hx, pdW_eq_pd _ _ hx, pdW_eq_pd _ _ hx]
  simp only [pd]; rw [fderiv_fun_sub hf hg]; rfl

lemma differentiableAt_of_contDiffOn_one {f : R3 → ℝ} (hf : ContDiffOn ℝ 1 f cubeQc) {x : R3}
    (hx : x ∈ cubeQ) : DifferentiableAt ℝ f x :=
  (hf.contDiffAt (cubeQc_mem_nhds hx)).differentiableAt (by norm_num)

/-- The flux vanishes outside `K`, in particular on `∂Q`. -/
lemma tFlux_eq_zero_of_not_mem {N : ℕ} {a M : ℝ} {P : TCoeff N} (hP : TClass a M N P)
    (u : R3 → ℝ) (i : Fin 3) {x : R3} (hx : x ∉ cubeK a) : tFlux P u i x = 0 := by
  unfold tFlux
  refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun j _ => ?_
  rw [image_eq_zero_of_notMem_tsupport fun h => hx ((hP.2 k i j).2.1 h)]
  ring

lemma not_mem_cubeK_of_boundary {a : ℝ} (ha : 0 < a) {x : R3} (hx : x ∈ cubeQc \ cubeQ) :
    x ∉ cubeK a := fun h => hx.2 (cubeK_subset_cubeQ ha h)

/-! ### The nonlinearity estimate -/

/-- `|Σₖ Σⱼ U^(k+1) Aₖⱼ aⱼ − Σₖ Σⱼ U′^(k+1) Aₖⱼ bⱼ| ≤ a₀ m (18 |U − U′| + 2 Σⱼ |aⱼ − bⱼ|)`
for `|A| ≤ a₀` and `U, U′, a` bounded by `m ≤ 1/2`; independent of `N`. -/
lemma alg_fluxT {N : ℕ} (A : Fin N → Fin 3 → ℝ) (U U' : ℝ) (a b : Fin 3 → ℝ) {a₀ m : ℝ}
    (ha₀ : 0 ≤ a₀) (hA : ∀ k j, |A k j| ≤ a₀) (hm : m ≤ 1 / 2) (ha : ∀ j, |a j| ≤ m)
    (hU : |U| ≤ m) (hU' : |U'| ≤ m) :
    |(∑ k : Fin N, ∑ j : Fin 3, U ^ (k.val + 1) * A k j * a j) -
        ∑ k : Fin N, ∑ j : Fin 3, U' ^ (k.val + 1) * A k j * b j| ≤
      a₀ * m * (18 * |U - U'| + 2 * ∑ j, |a j - b j|) := by
  have hm0 : 0 ≤ m := (abs_nonneg _).trans hU
  set W := |U - U'|
  set D := ∑ j, |a j - b j|
  have hW0 : 0 ≤ W := abs_nonneg _
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hterm : ∀ k : Fin N, ∀ j : Fin 3,
      |U ^ (k.val + 1) * A k j * a j - U' ^ (k.val + 1) * A k j * b j| ≤
        a₀ * (((k.val : ℝ) + 2) * m ^ k.val * m * W + m ^ k.val * m * |a j - b j|) := by
    intro k j
    set n := k.val
    have e : U ^ (n + 1) * A k j * a j - U' ^ (n + 1) * A k j * b j =
        A k j * ((U ^ (n + 1) - U' ^ (n + 1)) * a j) + A k j * (U' ^ (n + 1) * (a j - b j)) := by
      ring
    have h1 : |U ^ (n + 1) - U' ^ (n + 1)| ≤ W * ((n : ℝ) + 1) * m ^ n := by
      refine (abs_pow_sub_pow_le U U' (n + 1)).trans ?_
      rw [Nat.add_sub_cancel]; push_cast
      gcongr
      exact max_le hU hU'
    have h2 : |U' ^ (n + 1)| ≤ m ^ n * m := by
      rw [abs_pow, ← pow_succ]; exact pow_le_pow_left₀ (abs_nonneg _) hU' _
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_mul]
    have hA' := hA k j
    have hmn : 0 ≤ m ^ n := pow_nonneg hm0 n
    calc |A k j| * (|U ^ (n + 1) - U' ^ (n + 1)| * |a j|) +
          |A k j| * (|U' ^ (n + 1)| * |a j - b j|)
        ≤ a₀ * ((W * ((n : ℝ) + 1) * m ^ n) * m) + a₀ * ((m ^ n * m) * |a j - b j|) := by
          gcongr
          exact ha j
      _ ≤ a₀ * (((n : ℝ) + 2) * m ^ n * m * W + m ^ n * m * |a j - b j|) := by
          have : W * ((n : ℝ) + 1) * m ^ n * m ≤ ((n : ℝ) + 2) * m ^ n * m * W := by
            have := mul_nonneg (mul_nonneg hmn hm0) hW0
            nlinarith
          nlinarith [abs_nonneg (a j - b j)]
  have hsum : ∀ k : Fin N,
      ∑ j : Fin 3, a₀ * (((k.val : ℝ) + 2) * m ^ k.val * m * W + m ^ k.val * m * |a j - b j|) =
        (a₀ * m * (3 * W)) * (((k.val : ℝ) + 2) * m ^ k.val) + (a₀ * m * D) * m ^ k.val := by
    intro k; simp only [D, Fin.sum_univ_three]; ring
  rw [← Finset.sum_sub_distrib]
  calc |∑ k : Fin N, ((∑ j : Fin 3, U ^ (k.val + 1) * A k j * a j) -
          ∑ j : Fin 3, U' ^ (k.val + 1) * A k j * b j)|
      ≤ ∑ k : Fin N, ∑ j : Fin 3,
          a₀ * (((k.val : ℝ) + 2) * m ^ k.val * m * W + m ^ k.val * m * |a j - b j|) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        rw [← Finset.sum_sub_distrib]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hterm k j)
    _ = (a₀ * m * (3 * W)) * ∑ k : Fin N, (((k.val : ℝ) + 2) * m ^ k.val) +
          (a₀ * m * D) * ∑ k : Fin N, m ^ k.val := by
        rw [Finset.sum_congr rfl fun k _ => hsum k, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum]
    _ ≤ (a₀ * m * (3 * W)) * 6 + (a₀ * m * D) * 2 := by
        gcongr
        · exact sum_weighted_pow_le_six hm0 hm
        · exact sum_pow_le_two hm0 hm
    _ = a₀ * m * (18 * W + 2 * D) := by ring

lemma alg_energy (e : Fin 3 → ℝ) (W : ℝ) :
    ∑ i, |e i| * (18 * |W| + 2 * ∑ j, |e j|) ≤ 15 * ∑ i, e i ^ 2 + 27 * W ^ 2 := by
  simp only [Fin.sum_univ_three]
  nlinarith [sq_nonneg (|e 0| - |W|), sq_nonneg (|e 1| - |W|), sq_nonneg (|e 2| - |W|),
    sq_nonneg (|e 0| - |e 1|), sq_nonneg (|e 1| - |e 2|), sq_nonneg (|e 0| - |e 2|),
    sq_abs (e 0), sq_abs (e 1), sq_abs (e 2), sq_abs W]

/-! ### Uniqueness -/

/-- **Uniqueness of small solutions.** If `C_W |M| (ρ₀ + r₀)(15 + 27π²) < 1` and
`ρ₀ + r₀ ≤ 1/2`, two small solutions for the same coefficients (any `N`) and the same data `v`
(`‖v‖_{C⁴(Q̄)} ≤ ρ₀`) agree on `Q̄`. -/
theorem isSmallSolT_unique {a M : ℝ} (ha : 0 < a) {N : ℕ} {P : TCoeff N} (hP : TClass a M N P)
    {ρ₀ r₀ : ℝ} (hsmall : CW * |M| * (ρ₀ + r₀) * (15 + 27 * π ^ 2) < 1)
    (hhalf : ρ₀ + r₀ ≤ 1 / 2) {v u u' : R3 → ℝ}
    (hv : IsHarmData v) (hvρ : C4Le v ρ₀) (hu : IsSmallSolT P r₀ v u)
    (hu' : IsSmallSolT P r₀ v u') : ∀ x ∈ cubeQc, u x = u' x := by
  set a₀ := CW * |M|
  set m := ρ₀ + r₀
  have ha₀ : 0 ≤ a₀ := mul_nonneg CW_nonneg (abs_nonneg _)
  set w : R3 → ℝ := fun x => u x - u' x
  set G : Fin 3 → R3 → ℝ := fun i x => tFlux P u i x - tFlux P u' i x
  have hP1 : ∀ k i j, ContDiff ℝ 1 (P k i j) := fun k i j => (hP.2 k i j).1.of_le (by norm_num)
  have hw : ContDiffOn ℝ 2 w cubeQc := hu.1.sub hu'.1
  have hw1 : ContDiffOn ℝ 1 w cubeQc := hw.of_le (by norm_num)
  have hwb : ∀ x ∈ cubeQc \ cubeQ, w x = 0 := fun x hx => by
    simp [w, hu.2.2.1 x hx, hu'.2.2.1 x hx]
  have hpw : ∀ i, ContinuousOn (pdW i w) cubeQc := fun i => continuousOn_pdW hw i
  have hF : ∀ i, ContDiffOn ℝ 1 (tFlux P u i) cubeQc := contDiffOn_tFlux hP1 hu.1
  have hF' : ∀ i, ContDiffOn ℝ 1 (tFlux P u' i) cubeQc := contDiffOn_tFlux hP1 hu'.1
  have hG : ∀ i, ContDiffOn ℝ 1 (G i) cubeQc := fun i => (hF i).sub (hF' i)
  have hlap : ∀ x ∈ cubeQ, w x * lapW w x = ∑ i, -(w x * pdW i (G i) x) := by
    intro x hx
    have e1 := hu.2.1 x hx
    have e2 := hu'.2.1 x hx
    have hs : ∀ i, pdW i (G i) x = pdW i (tFlux P u i) x - pdW i (tFlux P u' i) x := fun i =>
      pdW_sub_of_mem hx (differentiableAt_of_contDiffOn_one (hF i) hx)
        (differentiableAt_of_contDiffOn_one (hF' i) hx) i
    have : lapW w x = -∑ i, pdW i (G i) x := by
      rw [lapW_sub hu.1 hu'.1 hx]
      simp only [hs, Finset.sum_sub_distrib]
      linarith
    rw [this, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  have hdw : ∀ x ∈ cubeQ, ∀ i, pdW i w x = pdW i u x - pdW i u' x := fun x hx i =>
    pdW_sub_of_mem hx (differentiableAt_of_contDiffOn_one (hu.1.of_le (by norm_num)) hx)
      (differentiableAt_of_contDiffOn_one (hu'.1.of_le (by norm_num)) hx) i
  have hGpt : ∀ x ∈ cubeQ, ∀ i, |G i x| ≤ a₀ * m * (18 * |w x| + 2 * ∑ j, |pdW j w x|) := by
    intro x hx i
    obtain ⟨hU, hDu⟩ := small_solT_bounds hv hvρ hu hx
    obtain ⟨hU', -⟩ := small_solT_bounds hv hvρ hu' hx
    have H := alg_fluxT (fun k j => P k i j x) (u x) (u' x) (fun j => pdW j u x)
      (fun j => pdW j u' x) ha₀ (fun k j => abs_entryT_le ha (hP.2 k i j) x) hhalf hDu hU hU'
    simp only [hdw x hx]
    simpa [G, tFlux, w] using H
  have hpt : ∀ x ∈ cubeQ, -∑ i, pdW i w x * G i x ≤
      a₀ * m * (15 * ∑ i, pdW i w x ^ 2 + 27 * w x ^ 2) := by
    intro x hx
    have hm0 : 0 ≤ a₀ * m := by
      obtain ⟨hU, -⟩ := small_solT_bounds hv hvρ hu hx
      exact mul_nonneg ha₀ ((abs_nonneg _).trans hU)
    calc -∑ i, pdW i w x * G i x ≤ ∑ i, |pdW i w x| * |G i x| := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_le_sum fun i _ => by
            rw [← abs_mul]; exact neg_le_abs _
      _ ≤ ∑ i, |pdW i w x| * (a₀ * m * (18 * |w x| + 2 * ∑ j, |pdW j w x|)) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hGpt x hx i) (abs_nonneg _)
      _ = a₀ * m * ∑ i, |pdW i w x| * (18 * |w x| + 2 * ∑ j, |pdW j w x|) := by
          rw [Finset.mul_sum Finset.univ
            (fun i => |pdW i w x| * (18 * |w x| + 2 * ∑ j, |pdW j w x|)) (a₀ * m)]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ a₀ * m * (15 * ∑ i, pdW i w x ^ 2 + 27 * w x ^ 2) :=
          mul_le_mul_of_nonneg_left (alg_energy (fun i => pdW i w x) (w x)) hm0
  set E := ∫ x in cubeQ, ∑ i, pdW i w x ^ 2
  set Z := ∫ x in cubeQ, w x ^ 2
  have hEc : ContinuousOn (fun x => ∑ i, pdW i w x ^ 2) cubeQc :=
    continuousOn_finsetSum _ fun i _ => (hpw i).pow 2
  have hZc : ContinuousOn (fun x => w x ^ 2) cubeQc := hw.continuousOn.pow 2
  have hE0 : 0 ≤ E := setIntegral_nonneg isOpen_cubeQ.measurableSet fun x _ =>
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hZ0 : 0 ≤ Z := setIntegral_nonneg isOpen_cubeQ.measurableSet fun x _ => sq_nonneg _
  have hm0 : 0 ≤ a₀ * m := by
    obtain ⟨hU, -⟩ := small_solT_bounds hv hvρ hu (x := fun _ => π / 2)
      (fun i _ => ⟨by positivity, by linarith [Real.pi_pos]⟩)
    exact mul_nonneg ha₀ ((abs_nonneg _).trans hU)
  have hpG : ∀ i, ContinuousOn (pdW i (G i)) cubeQc := fun i =>
    (contDiffOn_pdW (n := 0) (by simpa using hG i) i).continuousOn
  have hwG : ∀ i, IntegrableOn (fun x => w x * pdW i (G i) x) cubeQ := fun i =>
    integrableOn_cubeQ_of_continuousOn (hw.continuousOn.mul (hpG i))
  have hGw : ∀ i, IntegrableOn (fun x => pdW i w x * G i x) cubeQ := fun i =>
    integrableOn_cubeQ_of_continuousOn ((hpw i).mul (hG i).continuousOn)
  have hIBP : ∫ x in cubeQ, w x * lapW w x = ∑ i, ∫ x in cubeQ, pdW i w x * G i x := by
    rw [setIntegral_congr_fun isOpen_cubeQ.measurableSet hlap,
      integral_finsetSum (f := fun i x => -(w x * pdW i (G i) x)) _ fun i _ => (hwG i).neg]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_neg, integral_mul_pdW_eq hw1 (hG i) hwb i, neg_neg]
  have hGr := integral_grad_sq_eq hw hwb
  have hsumc : ContinuousOn (fun x => -∑ i, pdW i w x * G i x) cubeQc :=
    (continuousOn_finsetSum _ fun i _ => (hpw i).mul (hG i).continuousOn).neg
  have hEle : E ≤ a₀ * m * (15 * E + 27 * Z) := by
    calc E = -∫ x in cubeQ, w x * lapW w x := hGr
      _ = ∫ x in cubeQ, -∑ i, pdW i w x * G i x := by
          rw [hIBP, integral_neg, integral_finsetSum _ fun i _ => hGw i]
      _ ≤ ∫ x in cubeQ, a₀ * m * (15 * ∑ i, pdW i w x ^ 2 + 27 * w x ^ 2) :=
          setIntegral_mono_on (integrableOn_cubeQ_of_continuousOn hsumc)
            (integrableOn_cubeQ_of_continuousOn (continuousOn_const.mul
              ((continuousOn_const.mul hEc).add (continuousOn_const.mul hZc))))
            isOpen_cubeQ.measurableSet hpt
      _ = a₀ * m * (15 * E + 27 * Z) := by
          rw [integral_const_mul, integral_add
            ((integrableOn_cubeQ_of_continuousOn hEc).const_mul 15)
            ((integrableOn_cubeQ_of_continuousOn hZc).const_mul 27), integral_const_mul,
            integral_const_mul]
  have hP0 := poincare_cube hw1 hwb 0
  have hZE : Z ≤ π ^ 2 * E := by
    refine hP0.trans (mul_le_mul_of_nonneg_left (setIntegral_mono_on
      (integrableOn_cubeQ_of_continuousOn ((hpw 0).pow 2))
      (integrableOn_cubeQ_of_continuousOn hEc) isOpen_cubeQ.measurableSet fun x _ => ?_)
      (by positivity))
    exact Finset.single_le_sum (f := fun i => pdW i w x ^ 2) (fun i _ => sq_nonneg _)
      (Finset.mem_univ 0)
  have hE : E = 0 := by
    have h1 : E ≤ a₀ * m * (15 + 27 * π ^ 2) * E := by
      calc E ≤ a₀ * m * (15 * E + 27 * Z) := hEle
        _ ≤ a₀ * m * (15 * E + 27 * (π ^ 2 * E)) := by gcongr
        _ = a₀ * m * (15 + 27 * π ^ 2) * E := by ring
    have h2 : a₀ * m * (15 + 27 * π ^ 2) < 1 := hsmall
    nlinarith
  have hZ : Z = 0 := le_antisymm (by nlinarith) hZ0
  have hw0 := eq_zero_of_setIntegral_cubeQ hZc (fun x _ => sq_nonneg _) hZ
  intro x hx
  by_cases hQ : x ∈ cubeQ
  · have := hw0 x hQ
    have : w x = 0 := pow_eq_zero_iff (by norm_num) |>.mp this
    simpa [w, sub_eq_zero] using this
  · have := hwb x ⟨hx, hQ⟩
    simpa [w, sub_eq_zero] using this

/-! ### The explicit threshold and the Neumann map -/

/-- The explicit smallness threshold `1 / (4 (C_W |M| + 1)(15 + 27π²))`, independent of `N`. -/
noncomputable def uniqRadT (M : ℝ) : ℝ := 1 / (4 * (CW * |M| + 1) * (15 + 27 * π ^ 2))

lemma uniqRadT_pos (M : ℝ) : 0 < uniqRadT M := by
  have := CW_nonneg; unfold uniqRadT; positivity

/-- Below the explicit threshold both uniqueness conditions hold. -/
lemma small_of_le_uniqRadT {M ρ₀ r₀ : ℝ} (hρ : ρ₀ ≤ uniqRadT M) (hr : r₀ ≤ uniqRadT M) :
    CW * |M| * (ρ₀ + r₀) * (15 + 27 * π ^ 2) < 1 ∧ ρ₀ + r₀ ≤ 1 / 2 := by
  have hc : 0 ≤ CW * |M| := mul_nonneg CW_nonneg (abs_nonneg _)
  have hK : 0 < 15 + 27 * π ^ 2 := by positivity
  have hsum : ρ₀ + r₀ ≤ 2 * uniqRadT M := by linarith
  have e : CW * |M| * (2 * uniqRadT M) * (15 + 27 * π ^ 2) =
      CW * |M| / (2 * (CW * |M| + 1)) := by
    unfold uniqRadT; field_simp; ring
  refine ⟨?_, ?_⟩
  · calc CW * |M| * (ρ₀ + r₀) * (15 + 27 * π ^ 2) ≤
          CW * |M| * (2 * uniqRadT M) * (15 + 27 * π ^ 2) := by gcongr
      _ = CW * |M| / (2 * (CW * |M| + 1)) := e
      _ < 1 := by rw [div_lt_one (by positivity)]; linarith
  · have h2 : 2 * uniqRadT M ≤ 1 / 2 := by
      unfold uniqRadT
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Real.pi_pos, sq_nonneg π]
    linarith

/-- **The Neumann map is well defined.** For `ρ₀, r₀ ≤ uniqRadT M` and `ρ₀ ≤ ρ₁` (the existence
radius of `exists_isSmallSolT_C4`, not explicit), for every `N` and every `P ∈ 𝒯(a, M, N)`,
every admissible datum has a small solution, unique on `Q̄`. -/
theorem existsUnique_smallSolT {a : ℝ} (ha : 0 < a) (ha2 : a < π / 2) (M : ℝ) {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hr : r₀ ≤ uniqRadT M) :
    ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ∀ ρ₀, ρ₀ ≤ ρ₁ → ρ₀ ≤ uniqRadT M → ∀ N : ℕ, ∀ P : TCoeff N,
      TClass a M N P → ∀ v, IsHarmData v → C4Le v ρ₀ →
        (∃ u, IsSmallSolT P r₀ v u) ∧
        ∀ u u', IsSmallSolT P r₀ v u → IsSmallSolT P r₀ v u' → ∀ x ∈ cubeQc, u x = u' x := by
  obtain ⟨ρ₁, hρ₁, hex⟩ := exists_isSmallSolT_C4 ha ha2 M hr₀
  refine ⟨ρ₁, hρ₁, fun ρ₀ h1 h2 N P hP v hv hvρ => ⟨hex N P hP v hv (c4Le_mono hvρ h1), ?_⟩⟩
  obtain ⟨hs, hh⟩ := small_of_le_uniqRadT h2 hr
  exact fun u u' hu hu' => isSmallSolT_unique ha hP hs hh hv hvρ hu hu'

/-- Data hypothesis, "all pairs" form: every pair of small solutions has close Neumann data. -/
def TDataClose {N : ℕ} (ρ₀ r₀ δ : ℝ) (P P' : TCoeff N) : Prop :=
  ∀ v, IsHarmData v → C4Le v ρ₀ → ∀ u u', IsSmallSolT P r₀ v u → IsSmallSolT P' r₀ v u' →
    faceSq (fun x => u x - u' x) ≤ δ ^ 2

/-- Under the uniqueness conditions, δ-close Neumann maps give the "all pairs" form. -/
theorem tDataClose_of_neumannClose {a M : ℝ} (ha : 0 < a) {N : ℕ} {P P' : TCoeff N}
    (hP : TClass a M N P) (hP' : TClass a M N P') {ρ₀ r₀ δ : ℝ}
    (hsmall : CW * |M| * (ρ₀ + r₀) * (15 + 27 * π ^ 2) < 1) (hhalf : ρ₀ + r₀ ≤ 1 / 2)
    (hN : TNeumannClose ρ₀ r₀ δ P P') : TDataClose ρ₀ r₀ δ P P' := by
  intro v hv hvρ u u' hu hu'
  obtain ⟨w, w', hw, hw', hle⟩ := hN v hv hvρ
  have e₁ := isSmallSolT_unique ha hP hsmall hhalf hv hvρ hu hw
  have e₂ := isSmallSolT_unique ha hP' hsmall hhalf hv hvρ hu' hw'
  rw [faceSq_congr (g := fun x => w x - w' x) fun x hx => by simp [e₁ x hx, e₂ x hx]]
  exact hle

/-! ### Lemma G′: Green with a divergence term -/

/-- **Lemma G′.** For small solutions `u` (for `P`) and `u′` (for `P′`) with the same data and a
harmonic `v₀ ∈ C²`: `∫_Q Σᵢ (F_P(u) − F_{P′}(u′))ᵢ ∂ᵢv₀ = Σᵢ (∫_{xᵢ=π} − ∫_{xᵢ=0}) ∂ᵢ(u − u′) v₀`. -/
theorem lemmaGT {a M : ℝ} (ha : 0 < a) {N : ℕ} {P P' : TCoeff N} (hP : TClass a M N P)
    (hP' : TClass a M N P') {r₀ : ℝ} {v u u' : R3 → ℝ} (h₁ : IsSmallSolT P r₀ v u)
    (h₂ : IsSmallSolT P' r₀ v u') {v₀ : R3 → ℝ} (hv₀ : ContDiff ℝ 2 v₀)
    (hharm : ∀ x, lap v₀ x = 0) :
    ∫ x in cubeQ, ∑ i, (tFlux P u i x - tFlux P' u' i x) * pdW i v₀ x =
      ∑ i : Fin 3, ((∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π),
          pdW i (fun x => u x - u' x) (Fin.insertNth i π y) * v₀ (Fin.insertNth i π y)) -
        ∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π),
          pdW i (fun x => u x - u' x) (Fin.insertNth i 0 y) * v₀ (Fin.insertNth i 0 y)) := by
  have hP1 : ∀ k i j, ContDiff ℝ 1 (P k i j) := fun k i j => (hP.2 k i j).1.of_le (by norm_num)
  have hP1' : ∀ k i j, ContDiff ℝ 1 (P' k i j) := fun k i j =>
    (hP'.2 k i j).1.of_le (by norm_num)
  set H : Fin 3 → R3 → ℝ := fun i x => tFlux P u i x - tFlux P' u' i x
  have hF : ∀ i, ContDiffOn ℝ 1 (tFlux P u i) cubeQc := contDiffOn_tFlux hP1 h₁.1
  have hF' : ∀ i, ContDiffOn ℝ 1 (tFlux P' u' i) cubeQc := contDiffOn_tFlux hP1' h₂.1
  have hH : ∀ i, ContDiffOn ℝ 1 (H i) cubeQc := fun i => (hF i).sub (hF' i)
  have hHb : ∀ i, ∀ x ∈ cubeQc \ cubeQ, H i x = 0 := fun i x hx => by
    have hK := not_mem_cubeK_of_boundary ha hx
    simp [H, tFlux_eq_zero_of_not_mem hP u i hK, tFlux_eq_zero_of_not_mem hP' u' i hK]
  have hd : ContDiffOn ℝ 2 (fun x => u x - u' x) cubeQc := h₁.1.sub h₂.1
  have hv1 : ContDiffOn ℝ 1 v₀ cubeQc := (hv₀.of_le (by norm_num)).contDiffOn
  have hpv : ∀ i, ContinuousOn (pdW i v₀) cubeQc := fun i => continuousOn_pdW hv₀.contDiffOn i
  have hpH : ∀ i, ContinuousOn (pdW i (H i)) cubeQc := fun i =>
    (contDiffOn_pdW (n := 0) (by simpa using hH i) i).continuousOn
  have hG := green_cube hd hv₀.contDiffOn
  have hL : ∀ x ∈ cubeQ, (lapW (fun x => u x - u' x) x * v₀ x - (u x - u' x) * lapW v₀ x) =
      ∑ i, -(pdW i (H i) x * v₀ x) := by
    intro x hx
    have e1 := h₁.2.1 x hx
    have e2 := h₂.2.1 x hx
    have hs : ∀ i, pdW i (H i) x = pdW i (tFlux P u i) x - pdW i (tFlux P' u' i) x := fun i =>
      pdW_sub_of_mem hx (differentiableAt_of_contDiffOn_one (hF i) hx)
        (differentiableAt_of_contDiffOn_one (hF' i) hx) i
    rw [lapW_sub h₁.1 h₂.1 hx, lapW_eq_lap v₀ hx, hharm, mul_zero, sub_zero,
      Finset.sum_neg_distrib, ← Finset.sum_mul]
    simp only [hs, Finset.sum_sub_distrib]
    have : lapW u x - lapW u' x =
        -(∑ i, pdW i (tFlux P u i) x - ∑ i, pdW i (tFlux P' u' i) x) := by linarith
    rw [this]; ring
  have hint : ∀ i, IntegrableOn (fun x => pdW i (H i) x * v₀ x) cubeQ := fun i =>
    integrableOn_cubeQ_of_continuousOn ((hpH i).mul hv₀.continuous.continuousOn)
  have hint2 : ∀ i, IntegrableOn (fun x => H i x * pdW i v₀ x) cubeQ := fun i =>
    integrableOn_cubeQ_of_continuousOn ((hH i).continuousOn.mul (hpv i))
  have hLHS : ∫ x in cubeQ, ∑ i, (tFlux P u i x - tFlux P' u' i x) * pdW i v₀ x =
      ∫ x in cubeQ, ∑ i, -(pdW i (H i) x * v₀ x) := by
    change ∫ x in cubeQ, ∑ i, H i x * pdW i v₀ x = _
    rw [integral_finsetSum (f := fun i x => H i x * pdW i v₀ x) _ fun i _ => hint2 i,
      integral_finsetSum (f := fun i x => -(pdW i (H i) x * v₀ x)) _ fun i _ => (hint i).neg]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_mul_pdW_eq (hH i) hv1 (hHb i) i, integral_neg]
  rw [hLHS, ← setIntegral_congr_fun isOpen_cubeQ.measurableSet hL, hG]
  have hface : ∀ i : Fin 3, ∀ c : ℝ, c = 0 ∨ c = π → ∀ y ∈ Icc (0 : Fin 2 → ℝ) (fun _ => π),
      gFlux (fun x => u x - u' x) v₀ i (Fin.insertNth i c y) =
        pdW i (fun x => u x - u' x) (Fin.insertNth i c y) * v₀ (Fin.insertNth i c y) := by
    intro i c hc y hy
    have hcI : c ∈ Icc 0 π := by
      rcases hc with rfl | rfl
      · exact ⟨le_rfl, Real.pi_pos.le⟩
      · exact ⟨Real.pi_pos.le, le_rfl⟩
    have hb : Fin.insertNth i c y ∈ cubeQc \ cubeQ :=
      ⟨insertNth_mem_cubeQc i hcI hy, insertNth_not_mem_cubeQ i hc y⟩
    rw [gFlux, h₁.2.2.1 _ hb, h₂.2.2.1 _ hb, sub_self, zero_mul, sub_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [setIntegral_congr_fun measurableSet_Icc (hface i π (Or.inr rfl)),
    setIntegral_congr_fun measurableSet_Icc (hface i 0 (Or.inl rfl))]

end MathlibExt.Analysis.Scattering.QuasiTensorForward3D
