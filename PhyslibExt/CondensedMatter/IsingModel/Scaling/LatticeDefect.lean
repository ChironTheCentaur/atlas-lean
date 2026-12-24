/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LatticeLimitIdentify

/-!
# The Pointwise Angular Defect on the Lattice (`eq:defect`)

Piece 4b of Qiu's `sec:raw` (arXiv:2612.26587, `transfer.tex`, last paragraph). For a compact
set `K` of pairwise distinct configurations and a rounding allowance `R`,

`sup { |F_n(X) - F_n(Y)| : X/n ∈ K, O ∈ O(d), |Y - O X| ≤ R } → 0`

along the subsequence `isingSubseq` of #1063, where `F_n = normCorr` is Qiu's normalized
correlation and `O` acts on all sites at once.

The two inputs are carried as named hypotheses:
* `RawDiffBound d k`: Qiu's `eq:rawdiff` at `m = 0, 1` on a sup ball about every pairwise
  distinct configuration (the output of piece 3e);
* `MomentRotInv hd k`: the limit moments of #1063 are invariant under `O(d)` acting on the
  tests (Theorem `thm:intro` applied in `prop:transfer`; not circular, see HANDOFF_SECRAW.md).

* `orth_density_eq`: the moment densities of piece 4a at `x` and at `O x` agree there.
* `eq_defect`: Qiu's `eq:defect`, by compactness of `K` and of `O(d)`.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Transfer

open MeasureTheory Filter Topology Finset Metric
open StatMech.Lattice StatMech.Ising StatMech.Ising.Triviality StatMech.Ising.Criticality
open StatMech.Ising.Scaling StatMech.Ising.Scaling.LatticeReflection

variable {d : ℕ}

/-! ## Orthogonal matrices acting on configurations -/

/-- `O` is orthogonal: `Oᵀ O = 1`. -/
def IsOrth (O : Matrix (Fin d) (Fin d) ℝ) : Prop := O.transpose * O = 1

lemma IsOrth.mul_transpose {O : Matrix (Fin d) (Fin d) ℝ} (hO : IsOrth O) :
    O * O.transpose = 1 := mul_eq_one_comm.mp hO

lemma IsOrth.transpose {O : Matrix (Fin d) (Fin d) ℝ} (hO : IsOrth O) : IsOrth O.transpose := by
  unfold IsOrth; rw [Matrix.transpose_transpose]; exact hO.mul_transpose

lemma IsOrth.abs_le_one {O : Matrix (Fin d) (Fin d) ℝ} (hO : IsOrth O) (i j : Fin d) :
    |O i j| ≤ 1 := by
  have h : ∑ l, O l j * O l j = 1 := by
    have := congrFun (congrFun hO j) j
    simpa [Matrix.mul_apply] using this
  have : O i j * O i j ≤ ∑ l, O l j * O l j :=
    single_le_sum (f := fun l => O l j * O l j) (fun l _ => mul_self_nonneg _) (mem_univ i)
  rw [h] at this
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg (O i j)]

lemma IsOrth.mulVec_transpose_mulVec {O : Matrix (Fin d) (Fin d) ℝ} (hO : IsOrth O)
    (v : Fin d → ℝ) : O.transpose.mulVec (O.mulVec v) = v := by
  rw [Matrix.mulVec_mulVec, hO, Matrix.one_mulVec]

lemma IsOrth.mulVec_mulVec_transpose {O : Matrix (Fin d) (Fin d) ℝ} (hO : IsOrth O)
    (v : Fin d → ℝ) : O.mulVec (O.transpose.mulVec v) = v := by
  rw [Matrix.mulVec_mulVec, hO.mul_transpose, Matrix.one_mulVec]

lemma IsOrth.dist_mulVec_le {O : Matrix (Fin d) (Fin d) ℝ} (hO : IsOrth O) (v w : Fin d → ℝ) :
    dist (O.mulVec v) (O.mulVec w) ≤ d * dist v w := by
  refine (dist_pi_le_iff (by positivity)).mpr fun i => ?_
  rw [Real.dist_eq, ← Pi.sub_apply, ← Matrix.mulVec_sub]
  simp only [Matrix.mulVec, dotProduct, Pi.sub_apply]
  calc |∑ j, O i j * (v j - w j)| ≤ ∑ j, |O i j * (v j - w j)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin d, dist v w := by
        refine sum_le_sum fun j _ => ?_
        rw [abs_mul]
        have h1 := hO.abs_le_one i j
        have h2 : |v j - w j| ≤ dist v w := by rw [← Real.dist_eq]; exact dist_le_pi_dist v w j
        nlinarith [abs_nonneg (O i j), abs_nonneg (v j - w j)]
    _ = d * dist v w := by simp

/-- `O` acting on every site of a configuration. -/
def rotConf {k : ℕ} (O : Matrix (Fin d) (Fin d) ℝ) (x : Fin k → Fin d → ℝ) :
    Fin k → Fin d → ℝ := fun i => O.mulVec (x i)

lemma continuous_rotConf {k : ℕ} (O : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (rotConf (k := k) O) :=
  continuous_pi fun i => (continuous_const.matrix_mulVec (continuous_apply i))

lemma IsOrth.dist_rotConf_le {k : ℕ} {O : Matrix (Fin d) (Fin d) ℝ} (hO : IsOrth O)
    (x y : Fin k → Fin d → ℝ) : dist (rotConf O x) (rotConf O y) ≤ d * dist x y :=
  (dist_pi_le_iff (by positivity)).mpr fun i =>
    (hO.dist_mulVec_le _ _).trans (mul_le_mul_of_nonneg_left (dist_le_pi_dist x y i)
      (Nat.cast_nonneg _))

lemma IsOrth.det_abs {O : Matrix (Fin d) (Fin d) ℝ} (hO : IsOrth O) : |O.det| = 1 := by
  have h := congrArg Matrix.det hO
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  have : |O.det| * |O.det| = 1 := by rw [← abs_mul, h, abs_one]
  nlinarith [abs_nonneg O.det]

lemma IsOrth.measurePreserving_mulVec {O : Matrix (Fin d) (Fin d) ℝ} (hO : IsOrth O) :
    MeasurePreserving O.mulVec (volume : Measure (Fin d → ℝ)) volume := by
  refine ⟨(continuous_const.matrix_mulVec continuous_id).measurable, ?_⟩
  have hdet : LinearMap.det (Matrix.toLin' O) ≠ 0 := by
    rw [LinearMap.det_toLin']; intro h; have := hO.det_abs; rw [h] at this; simp at this
  have := Real.map_linearMap_volume_pi_eq_smul_volume_pi hdet
  rw [LinearMap.det_toLin', abs_inv, hO.det_abs, inv_one, ENNReal.ofReal_one, one_smul] at this
  have e : (Matrix.toLin' O : (Fin d → ℝ) → Fin d → ℝ) = O.mulVec := by
    funext v; exact Matrix.toLin'_apply O v
  rwa [e] at this

lemma IsOrth.measurePreserving_rotConf {k : ℕ} {O : Matrix (Fin d) (Fin d) ℝ} (hO : IsOrth O) :
    MeasurePreserving (rotConf (k := k) O) volume volume :=
  measurePreserving_pi (fun _ => volume) (fun _ => volume) fun _ => hO.measurePreserving_mulVec

/-- `rotConf O` as a measurable equivalence (inverse `rotConf Oᵀ`). -/
noncomputable def IsOrth.rotEquiv {k : ℕ} {O : Matrix (Fin d) (Fin d) ℝ} (hO : IsOrth O) :
    (Fin k → Fin d → ℝ) ≃ᵐ (Fin k → Fin d → ℝ) where
  toFun := rotConf O
  invFun := rotConf O.transpose
  left_inv x := funext fun i => hO.mulVec_transpose_mulVec (x i)
  right_inv x := funext fun i => hO.mulVec_mulVec_transpose (x i)
  measurable_toFun := (continuous_rotConf O).measurable
  measurable_invFun := (continuous_rotConf O.transpose).measurable

/-! ## The named inputs -/

/-- **Qiu's `eq:rawdiff` at `m = 0, 1`** (the output of piece 3e): about every pairwise distinct
configuration there is a sup ball of radius `2 r` on which, for `n ≥ N₀`, `|F_n| ≤ C` and
`n |F_n(X + e_{ij}) - F_n(X)| ≤ C`. -/
def RawDiffBound (d k : ℕ) : Prop :=
  ∀ x₀ : Fin k → Fin d → ℝ, Pairwise (fun i i' => x₀ i ≠ x₀ i') →
    ∃ r > 0, ∃ C ≥ 0, ∃ N₀ : ℕ,
      (∀ n ≥ N₀, ∀ X : Fin k → Site d,
        (fun i => scalePt n (X i)) ∈ closedBall x₀ (2 * r) → |normCorr d n k X| ≤ C) ∧
      (∀ n ≥ N₀, ∀ X : Fin k → Site d, ∀ i j,
        (fun i => scalePt n (X i)) ∈ closedBall x₀ (2 * r) →
        (fun i' => scalePt n ((X + unitStep i j) i')) ∈ closedBall x₀ (2 * r) →
        (n : ℝ) * |normCorr d n k (X + unitStep i j) - normCorr d n k X| ≤ C)

/-- **Rotation invariance of the limit moments on separated tests**:
`M_k^{A'}(t ∘ Oᵀ) = M_k^A(t)` for orthogonal `O`, whenever both box radii contain the supports and
the supports of different labels are at sup distance at least some `δ > 0` (Qiu `thm:sep` gives
only disjointly supported tests; that is all `eq:defect` uses). -/
def MomentRotInv [MomentScales d] (hd : 2 < d) (k : ℕ) : Prop :=
  ∀ O : Matrix (Fin d) (Fin d) ℝ, IsOrth O → ∀ A A' : Fin k → ℕ, (∀ i, 1 ≤ A i) →
    (∀ i, 1 ≤ A' i) → ∀ t : Fin k → (Fin d → ℝ) → ℝ, (∀ i, Continuous (t i)) →
    (∃ δ > 0, ∀ i i', i ≠ i' → ∀ y y', t i y ≠ 0 → t i' y' ≠ 0 → δ ≤ dist y y') →
    (∀ i, SupportedIn (A i : ℝ) (t i)) →
    (∀ i, SupportedIn (A' i : ℝ) fun z => t i (O.transpose.mulVec z)) →
    isingMoment hd k A' (fun i z => t i (O.transpose.mulVec z)) = isingMoment hd k A t

/-- Moment densities in the sense of piece 4a, on the sup ball of radius `r` about `x₀`. -/
def IsMomentDensity [MomentScales d] (hd : 2 < d) {k : ℕ} (x₀ : Fin k → Fin d → ℝ) (r : ℝ)
    (f : (Fin k → Fin d → ℝ) → ℝ) : Prop :=
  ContinuousOn f (closedBall x₀ r) ∧
    ∀ s, 0 ≤ s → s < r → ∀ A : Fin k → ℕ, (∀ i, 1 ≤ A i) →
      ∀ t : Fin k → (Fin d → ℝ) → ℝ, ProdTestIn x₀ s t →
        (∀ i, SupportedIn (A i : ℝ) (t i)) →
        isingMoment hd k A t = ∫ x, f x * ∏ i, t i (x i)

/-! ## Densities at `x` and `O x` agree -/

/-- **Rotation of densities.** If `f₁` is a moment density about `x₀` and `f₂` one about
`O x₀`, then under rotation invariance of the moments `f₂ (O x₀) = f₁ x₀`. -/
theorem orth_density_eq [MomentScales d] (hd : 2 < d) {k : ℕ} (hrot : MomentRotInv hd k)
    {O : Matrix (Fin d) (Fin d) ℝ} (hO : IsOrth O) {x₀ : Fin k → Fin d → ℝ}
    (hx : Pairwise fun i i' => x₀ i ≠ x₀ i') {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    {f₁ f₂ : (Fin k → Fin d → ℝ) → ℝ}
    (h₁ : IsMomentDensity hd x₀ r₁ f₁) (h₂ : IsMomentDensity hd (rotConf O x₀) r₂ f₂) :
    f₂ (rotConf O x₀) = f₁ x₀ := by
  set D : ℝ := (d : ℝ)
  have hD : 0 ≤ D := Nat.cast_nonneg _
  -- a gap between the distinct points of `x₀`
  obtain ⟨g, hg0, hg⟩ : ∃ g > 0, ∀ i i', i ≠ i' → g ≤ dist (x₀ i) (x₀ i') := by
    classical
    let f : Fin k × Fin k → ℝ := fun p => if p.1 = p.2 then 1 else dist (x₀ p.1) (x₀ p.2)
    have hf : ∀ p, 0 < f p := by
      intro p
      by_cases h : p.1 = p.2
      · simp [f, h]
      · simp only [f, h, ite_false]; exact dist_pos.mpr (hx h)
    rcases isEmpty_or_nonempty (Fin k × Fin k) with hE | hE
    · exact ⟨1, one_pos, fun i i' _ => (IsEmpty.false (i, i')).elim⟩
    · obtain ⟨p₀, hp₀⟩ := Finite.exists_min f
      refine ⟨f p₀, hf p₀, fun i i' h => ?_⟩
      have := hp₀ (i, i')
      simpa [f, h] using this
  set ρ := min (min r₁ (g / 3)) (r₂ / (D + 1)) with hρ
  have hρ0 : 0 < ρ := lt_min (lt_min hr₁ (by positivity)) (by positivity)
  have hρ1 : ρ ≤ r₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hρg : ρ ≤ g / 3 := (min_le_left _ _).trans (min_le_right _ _)
  have hρ2 : D * ρ < r₂ := by
    have : ρ ≤ r₂ / (D + 1) := min_le_right _ _
    have h' : D * ρ ≤ D * (r₂ / (D + 1)) := mul_le_mul_of_nonneg_left this hD
    have : D * (r₂ / (D + 1)) < r₂ := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  have hmaps : ∀ y ∈ ball x₀ ρ, rotConf O y ∈ closedBall (rotConf O x₀) r₂ := by
    intro y hy
    rw [mem_closedBall]
    have := hO.dist_rotConf_le y x₀
    have : dist y x₀ < ρ := hy
    nlinarith
  have hc₂ : ContinuousOn (fun y => f₂ (rotConf O y)) (ball x₀ ρ) :=
    h₂.1.comp (continuous_rotConf O).continuousOn hmaps
  have heq := eqOn_of_integral_prod_eq (h₁.1.mono (ball_subset_closedBall.trans
      (closedBall_subset_closedBall hρ1))) hc₂ (fun s hs hsρ t ht => ?_)
    (mem_ball_self hρ0)
  · exact heq.symm
  -- the rotated test
  set t' : Fin k → (Fin d → ℝ) → ℝ := fun i z => t i (O.transpose.mulVec z) with ht'
  have hs₁ : s < r₁ := lt_of_lt_of_le hsρ hρ1
  have hDs : D * s < r₂ := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hsρ.le hD) hρ2
  have ht'test : ProdTestIn (rotConf O x₀) (D * s) t' := by
    refine ⟨fun i => (ht.1 i).comp (continuous_const.matrix_mulVec continuous_id), ?_⟩
    intro i z hz
    have hw := ht.2 i _ hz
    rw [mem_closedBall] at hw ⊢
    have := hO.dist_mulVec_le (O.transpose.mulVec z) (x₀ i)
    rw [hO.mulVec_mulVec_transpose] at this
    calc dist z (rotConf O x₀ i) ≤ D * dist (O.transpose.mulVec z) (x₀ i) := this
      _ ≤ D * s := mul_le_mul_of_nonneg_left hw hD
  have hA := supportedIn_of_prodTestIn hs₁.le ht
  have hA' := supportedIn_of_prodTestIn hDs.le ht'test
  have e1 := h₁.2 s hs hs₁ _ (fun _ => Nat.le_add_left 1 _) t ht hA
  have e2 := h₂.2 (D * s) (mul_nonneg hD hs) hDs _ (fun _ => Nat.le_add_left 1 _) t' ht'test hA'
  have hsep : ∃ δ > 0, ∀ i i', i ≠ i' → ∀ y y', t i y ≠ 0 → t i' y' ≠ 0 → δ ≤ dist y y' := by
    refine ⟨g / 3, by positivity, fun i i' hii y y' hy hy' => ?_⟩
    have h1 := mem_closedBall.mp (ht.2 i y hy)
    have h2 := mem_closedBall.mp (ht.2 i' y' hy')
    have h3 := hg i i' hii
    have h4 := dist_triangle4 (x₀ i) y y' (x₀ i')
    rw [dist_comm (x₀ i) y] at h4
    linarith
  have e3 := hrot O hO _ _ (fun _ => Nat.le_add_left 1 _) (fun _ => Nat.le_add_left 1 _) t ht.1
    hsep hA hA'
  rw [← e1, ← e3, e2]
  -- change of variables `z = O y`
  have hmp : MeasurePreserving (hO.rotEquiv (k := k)) volume volume :=
    hO.measurePreserving_rotConf
  have hcv := hmp.integral_comp' (fun z => f₂ z * ∏ i, t' i (z i))
  rw [← hcv]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [IsOrth.rotEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, ht', rotConf,
    hO.mulVec_transpose_mulVec]

/-! ## The one-point case -/

/-- **The one-point case** (Qiu: "constant in space"): `F_n` of one site does not depend on the
site, by translation invariance of the critical free state. -/
theorem normCorr_one_eq (hd : 2 < d) (n : ℕ) (X Y : Fin 1 → Site d) :
    normCorr d n 1 X = normCorr d n 1 Y := by
  unfold normCorr spinCorr
  congr 1
  have h := Criticality.freeState_spinProd_shift_eq_at_betaC hd
    (Multiplicative.ofAdd (X 0 - Y 0)) {X 0}
  have e : ∀ ω, spin (ConfigSpace.shift (Multiplicative.ofAdd (X 0 - Y 0)) ω) (X 0) =
      spin ω (Y 0) := by
    intro ω
    change spin ω ((Multiplicative.ofAdd (X 0 - Y 0))⁻¹ • X 0) = _
    rw [ofAdd_inv_smul, sub_sub_cancel]
  simp only [spinProd, prod_singleton, e] at h
  simp only [Fin.prod_univ_one]
  exact h.symm

/-! ## `eq:defect` -/

lemma roundSite_scalePt {n : ℕ} (hn : 1 ≤ n) {k : ℕ} (X : Fin k → Site d) :
    roundSite n (fun i => scalePt n (X i)) = X := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  funext i j
  simp [roundSite, scalePt, mul_div_cancel₀ _ hn']

lemma IsOrth.pairwise_ne {k : ℕ} {O : Matrix (Fin d) (Fin d) ℝ} (hO : IsOrth O)
    {x : Fin k → Fin d → ℝ} (hx : Pairwise fun i i' => x i ≠ x i') :
    Pairwise fun i i' => rotConf O x i ≠ rotConf O x i' := by
  intro i i' hii' h
  apply hx hii'
  have := congrArg O.transpose.mulVec h
  simpa [rotConf, hO.mulVec_transpose_mulVec] using this

/-- **Qiu's `eq:defect`** along `isingSubseq`, from `eq:rawdiff` at `m ≤ 1` (`RawDiffBound`) and
rotation invariance of the limit moments (`MomentRotInv`): for a compact set `K` of pairwise
distinct configurations and a rounding allowance `R`, eventually
`|F_n(X) - F_n(Y)| < ε` whenever `X/n ∈ K`, `O` is orthogonal and `|Y - O X| ≤ R`
coordinatewise. -/
theorem eq_defect [MomentScales d]
    (hd : 2 < d) {k : ℕ} (hraw : RawDiffBound d k) (hrot : MomentRotInv hd k)
    {K : Set (Fin k → Fin d → ℝ)} (hK : IsCompact K)
    (hKd : ∀ x ∈ K, Pairwise fun i i' => x i ≠ x i') (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ X Y : Fin k → Site d, ∀ O : Matrix (Fin d) (Fin d) ℝ, IsOrth O →
      (fun i => scalePt (isingSubseq hd m) (X i)) ∈ K →
      (∀ i j, |(Y i j : ℝ) - O.mulVec (fun l => (X i l : ℝ)) j| ≤ R) →
      |normCorr d (isingSubseq hd m) k X - normCorr d (isingSubseq hd m) k Y| < ε := by
  by_contra hcon
  rw [not_eventually] at hcon
  simp only [not_forall, not_lt] at hcon
  obtain ⟨ψ, hψ, hψP⟩ := extraction_of_frequently_atTop hcon
  choose X Y O hO hXK hYR hge using hψP
  set n : ℕ → ℕ := fun m => isingSubseq hd (ψ m) with hn
  set p : ℕ → Fin k → Fin d → ℝ := fun m i => scalePt (n m) (X m i) with hp
  obtain ⟨x, hxK, φ₁, hφ₁, hpx⟩ := hK.tendsto_subseq (x := p) hXK
  -- a convergent subsequence of the rotations
  set P : ℕ → Fin d → Fin d → ℝ := fun m i j => O (φ₁ m) i j with hP
  have hPmem : ∀ m, P m ∈ closedBall (0 : Fin d → Fin d → ℝ) 1 := by
    intro m
    rw [mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i =>
      (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_
    rw [Real.norm_eq_abs]; exact (hO (φ₁ m)).abs_le_one i j
  obtain ⟨Ps, -, φ₂, hφ₂, hPs⟩ := (isCompact_closedBall (0 : Fin d → Fin d → ℝ) 1).tendsto_subseq
    hPmem
  set Os : Matrix (Fin d) (Fin d) ℝ := Matrix.of Ps with hOs
  have hentry : ∀ i j, Tendsto (fun m => O (φ₁ (φ₂ m)) i j) atTop (𝓝 (Os i j)) := by
    intro i j
    have := ((continuous_apply j).comp (continuous_apply i)).tendsto Ps |>.comp hPs
    simpa [Function.comp_def, hP, hOs] using this
  have hOs_orth : IsOrth Os := by
    funext i j
    have hlim : Tendsto (fun m => ∑ l, O (φ₁ (φ₂ m)) l i * O (φ₁ (φ₂ m)) l j) atTop
        (𝓝 (∑ l, Os l i * Os l j)) :=
      tendsto_finsetSum _ fun l _ => (hentry l i).mul (hentry l j)
    have hconst : ∀ m, ∑ l, O (φ₁ (φ₂ m)) l i * O (φ₁ (φ₂ m)) l j = (1 : Matrix (Fin d)
        (Fin d) ℝ) i j := by
      intro m
      have := congrFun (congrFun (hO (φ₁ (φ₂ m))) i) j
      simpa [Matrix.mul_apply] using this
    simp only [hconst] at hlim
    have := tendsto_nhds_unique hlim tendsto_const_nhds
    simpa [Matrix.mul_apply] using this
  -- the two limit points and their densities
  set τ : ℕ → ℕ := fun m => φ₁ (φ₂ m) with hτ
  have hτm : StrictMono τ := hφ₁.comp hφ₂
  have hψτ : StrictMono fun m => ψ (τ m) := hψ.comp hτm
  have hψτt : Tendsto (fun m => ψ (τ m)) atTop atTop := hψτ.tendsto_atTop
  have hnt : Tendsto (fun m => n (τ m)) atTop atTop := (tendsto_isingSubseq hd).comp hψτt
  set x' := rotConf Os x
  have hxd := hKd x hxK
  have hx'd := hOs_orth.pairwise_ne hxd
  obtain ⟨r₁, hr₁, C₁, hC₁, N₁, hB₁, hL₁⟩ := hraw x hxd
  obtain ⟨r₂, hr₂, C₂, hC₂, N₂, hB₂, hL₂⟩ := hraw x' hx'd
  obtain ⟨f₁, hf₁c, hf₁u, hf₁id⟩ := lattice_limit_identify hd x hr₁ hC₁ N₁ hB₁ hL₁
  obtain ⟨f₂, hf₂c, hf₂u, hf₂id⟩ := lattice_limit_identify hd x' hr₂ hC₂ N₂ hB₂ hL₂
  have hfeq : f₂ x' = f₁ x :=
    orth_density_eq hd hrot hOs_orth hxd hr₁ hr₂ ⟨hf₁c, hf₁id⟩ ⟨hf₂c, hf₂id⟩
  -- uniform convergence along the extracted scales
  have hu₁ : TendstoUniformlyOn (fun m => roundedCorr d (n (τ m)) k) f₁ atTop
      (closedBall x r₁) := fun u hu => hψτt.eventually (hf₁u u hu)
  have hu₂ : TendstoUniformlyOn (fun m => roundedCorr d (n (τ m)) k) f₂ atTop
      (closedBall x' r₂) := fun u hu => hψτt.eventually (hf₂u u hu)
  -- the points converge
  have hpt : Tendsto (fun m => p (τ m)) atTop (𝓝 x) := hpx.comp hφ₂.tendsto_atTop
  set q : ℕ → Fin k → Fin d → ℝ := fun m i => scalePt (n (τ m)) (Y (τ m) i) with hq
  have hrot_t : Tendsto (fun m => rotConf (O (τ m)) (p (τ m))) atTop (𝓝 x') := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    simp only [rotConf, Matrix.mulVec, dotProduct, x']
    refine tendsto_finsetSum _ fun l _ => (hentry j l).mul ?_
    exact ((continuous_apply l).comp (continuous_apply i)).tendsto x |>.comp hpt
  have hinv : Tendsto (fun m => 1 / (n (τ m) : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def, one_div] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hnt))
  have hqd : ∀ m, 1 ≤ n (τ m) →
      dist (q m) (rotConf (O (τ m)) (p (τ m))) ≤ max R 0 * (1 / (n (τ m) : ℝ)) := by
    intro m hm
    have hN : (0 : ℝ) < n (τ m) := by exact_mod_cast hm
    refine (dist_pi_le_iff (by positivity)).mpr fun i =>
      (dist_pi_le_iff (by positivity)).mpr fun j => ?_
    have hmv : (O (τ m)).mulVec (p (τ m) i) =
        (1 / (n (τ m) : ℝ)) • (O (τ m)).mulVec (fun l => (X (τ m) i l : ℝ)) := by
      rw [← Matrix.mulVec_smul]
      congr 1
      funext l
      simp [hp, scalePt, div_eq_inv_mul]
    rw [Real.dist_eq]
    simp only [hq, rotConf, hmv, scalePt, Pi.smul_apply, smul_eq_mul]
    rw [show (Y (τ m) i j : ℝ) / n (τ m) - 1 / n (τ m) *
        (O (τ m)).mulVec (fun l => (X (τ m) i l : ℝ)) j =
        ((Y (τ m) i j : ℝ) - (O (τ m)).mulVec (fun l => (X (τ m) i l : ℝ)) j) *
          (1 / n (τ m)) by ring]
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / n (τ m))]
    exact mul_le_mul_of_nonneg_right ((hYR (τ m) i j).trans (le_max_left _ _))
      (by positivity)
  have hqt : Tendsto q atTop (𝓝 x') := by
    rw [tendsto_iff_dist_tendsto_zero]
    have h1 : Tendsto (fun m => max R 0 * (1 / (n (τ m) : ℝ)) +
        dist (rotConf (O (τ m)) (p (τ m))) x') atTop (𝓝 (max R 0 * 0 + 0)) :=
      (hinv.const_mul _).add (tendsto_iff_dist_tendsto_zero.mp hrot_t)
    rw [mul_zero, add_zero] at h1
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h1
    filter_upwards [hnt.eventually_ge_atTop 1] with m hm
    have h1 := hqd m hm
    have h2 := dist_triangle (q m) (rotConf (O (τ m)) (p (τ m))) x'
    linarith
  have hwithin : ∀ {z : ℕ → Fin k → Fin d → ℝ} {c : Fin k → Fin d → ℝ} {ρ : ℝ}, 0 < ρ →
      Tendsto z atTop (𝓝 c) → Tendsto z atTop (𝓝[closedBall c ρ] c) := by
    intro z c ρ hρ hz
    exact tendsto_nhdsWithin_iff.mpr ⟨hz, hz.eventually (closedBall_mem_nhds c hρ)⟩
  have hc₁ := (hu₁.tendsto_comp (hf₁c x (mem_closedBall_self hr₁.le)) (hwithin hr₁ hpt))
  have hc₂ := (hu₂.tendsto_comp (hf₂c x' (mem_closedBall_self hr₂.le)) (hwithin hr₂ hqt))
  have hdiff := (hc₁.sub hc₂).abs
  rw [hfeq, sub_self, abs_zero] at hdiff
  obtain ⟨m, hm⟩ := ((hdiff.eventually (gt_mem_nhds hε)).and
    (hnt.eventually_ge_atTop 1)).exists
  obtain ⟨hlt, hm1⟩ := hm
  have hX : roundedCorr d (n (τ m)) k (p (τ m)) = normCorr d (n (τ m)) k (X (τ m)) := by
    simp only [roundedCorr, hp]; rw [roundSite_scalePt hm1]
  have hY : roundedCorr d (n (τ m)) k (q m) = normCorr d (n (τ m)) k (Y (τ m)) := by
    simp only [roundedCorr, hq]; rw [roundSite_scalePt hm1]
  rw [hX, hY] at hlt
  exact absurd (hge (τ m)) (not_le.mpr hlt)

end StatMech.Ising.Scaling.Transfer
