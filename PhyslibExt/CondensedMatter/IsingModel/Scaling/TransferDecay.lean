/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.TransferStep
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.SpectralMultiplier
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LagrangeContour

/-!
# Decay of transfer differences and the mesh Lagrange step (Qiu, `sec:raw`, piece 3e-1/3e-2)

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
Section `sec:raw`, the assembly of `eq:rawdiff`:

* "On the smeared form the remaining difference of order `a = q - j` has spectral multiplier
  `t^{2ℓ} (t - 1)^a`, of modulus at most `(C q / n)^a` since `ℓ ≥ c' n`." In abstract form
  (`StepData.norm_diff_le`): if `a` and `b` sit `ℓ` steps inside the half space
  (`τ_{-ℓb} Θ a`, `τ_{-ℓb} b` local), then the `q`-th forward difference of `j ↦ ⟪a, τ_{jb} b⟫`
  at `0` is at most `‖a‖ ‖b‖ (q / (2ℓ))^q`.
* "For `1 ≤ l ≤ c₀ n` choose `l` mesh nodes there with spacing at least `c₂/l`, by rounding
  equally spaced interior nodes" (`exists_mesh_nodes`); one Lagrange step on the mesh `n⁻¹ ℤ`
  (`norm_le_of_mesh`, from `LagrangeContour.norm_le_exp_neg`); and "apply this successively in
  reverse order, always keeping the remaining parameters on their real meshes"
  (`norm_le_of_mesh_iter`: `‖G 0‖ ≤ C K^J e^{-θ^J M}`).

The lattice instance (smeared products, the binomial cutoff identity) and the Fourier inversion
are in later pieces.
-/

@[expose] public section

open UniformSpace Finset

namespace StatMech.Ising.Scaling.TransferDecay

open StatMech.Ising.Scaling.ReflectionSemigroup
open StatMech.Ising.Scaling.ReflectionSemigroup.OSVec
open StatMech.Ising.Scaling.TransferStep

local notation "⟪" x ", " y "⟫" => @inner ℂ _ _ x y

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable {R : F →ₗᵢ[ℂ] F} {V : Submodule ℂ F} (D : StepData R V)

namespace StepData'

theorem inner_iterate_U (n : ℕ) (x y : F) : ⟪(⇑D.U)^[n] x, (⇑D.U)^[n] y⟫ = ⟪x, y⟫ := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      LinearIsometry.inner_map_map, ih]

theorem iterate_U_iterate_U' (n : ℕ) (x : F) : (⇑D.U)^[n] ((⇑D.U')^[n] x) = x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply', D.U_U', ih]

/-- The `q`-th forward difference of the shift correlations `j ↦ ⟪a, τ_{jb} b⟫` at `0`. -/
noncomputable def diff (a b : F) (q : ℕ) : ℂ :=
  ∑ j ∈ range (q + 1), ((-1 : ℂ) ^ (q - j) * (q.choose j : ℂ)) * ⟪a, (⇑D.U)^[j] b⟫

variable [hF : Fact ((∀ x, R (R x) = x) ∧ IsRP R V)]

theorem norm_mk_le (x : F) (hx : x ∈ V) :
    ‖((OSVec.mk x hx : OSVec R V) : Completion (OSVec R V))‖ ≤ ‖x‖ := by
  rw [Completion.norm_coe]; exact norm_le _

/-- The difference as a matrix element of `S^{2ℓ} (S - 1)^q`. -/
theorem diff_eq_inner (a b : F) (ℓ q : ℕ) (ha : (⇑D.U')^[ℓ] (R a) ∈ V)
    (hb : (⇑D.U')^[ℓ] b ∈ V) :
    diff D a b q = ⟪((OSVec.mk _ ha : OSVec R V) : Completion (OSVec R V)),
        (D.S ^ (2 * ℓ) * (D.S - 1) ^ q)
          ((OSVec.mk _ hb : OSVec R V) : Completion (OSVec R V))⟫ := by
  have hexp : (D.S - 1) ^ q = ∑ j ∈ range (q + 1),
      ((-1 : ℂ) ^ (q - j) * (q.choose j : ℂ)) • D.S ^ j := by
    rw [sub_eq_add_neg, (Commute.neg_right (Commute.one_right D.S)).add_pow]
    refine sum_congr rfl fun j _ => ?_
    rw [neg_pow, one_pow, mul_one, Algebra.smul_def, map_mul, map_pow, map_neg, map_one,
      map_natCast, mul_assoc]
    exact (((Commute.neg_one_left _).pow_left _).mul_left (Nat.cast_commute _ _)).eq.symm
  rw [hexp, Finset.mul_sum, _root_.sum_apply, inner_sum, diff]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_smul_comm, _root_.smul_apply, inner_smul_right, ← pow_add,
    D.inner_S_pow_mk a b ℓ _ ha hb, show 2 * ℓ + j = ℓ + (j + ℓ) by ring,
    Function.iterate_add_apply, Function.iterate_add_apply, iterate_U_iterate_U',
    inner_iterate_U]

/-- **Decay of transfer differences** (Qiu: "the remaining difference of order `a` has spectral
multiplier `t^{2ℓ}(t-1)^a`"): if `τ_{-ℓb} Θ a` and `τ_{-ℓb} b` are local, the `q`-th forward
difference of `j ↦ ⟪a, τ_{jb} b⟫` at `0` is at most `‖a‖ ‖b‖ (q / (2ℓ))^q`. -/
theorem norm_diff_le (a b : F) (ℓ q : ℕ) (hℓ : 1 ≤ ℓ) (ha : (⇑D.U')^[ℓ] (R a) ∈ V)
    (hb : (⇑D.U')^[ℓ] b ∈ V) :
    ‖diff D a b q‖ ≤ ‖a‖ * ‖b‖ * ((q : ℝ) / (2 * ℓ)) ^ q := by
  rw [diff_eq_inner D a b ℓ q ha hb]
  have hop := ContinuousLinearMap.norm_pow_mul_sub_one_pow_le D.nonneg_S D.norm_S_le q ℓ hℓ
  have hA : ‖((OSVec.mk _ ha : OSVec R V) : Completion (OSVec R V))‖ ≤ ‖a‖ := by
    refine (norm_mk_le _ ha).trans (le_of_eq ?_)
    exact (LinearIsometry.norm_map R _).symm.trans (by
      rw [StepData.refl_iterate_U', hF.out.1, StepData.norm_iterate_U])
  have hB : ‖((OSVec.mk _ hb : OSVec R V) : Completion (OSVec R V))‖ ≤ ‖b‖ :=
    (norm_mk_le _ hb).trans (le_of_eq (D.norm_iterate_U' ℓ b))
  have hq : 0 ≤ ((q : ℝ) / (2 * ℓ)) ^ q := by positivity
  calc _ ≤ ‖((OSVec.mk _ ha : OSVec R V) : Completion (OSVec R V))‖ *
        ‖(D.S ^ (2 * ℓ) * (D.S - 1) ^ q) ((OSVec.mk _ hb : OSVec R V) :
          Completion (OSVec R V))‖ := norm_inner_le_norm _ _
    _ ≤ ‖a‖ * (((q : ℝ) / (2 * ℓ)) ^ q * ‖b‖) := by
        refine mul_le_mul hA (((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul hop hB (norm_nonneg _) hq))) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by ring

end StepData'

/-! ### The Lagrange step on the lattice mesh -/

section MeshLagrange

open LagrangeContour Metric

/-- Node constants for an interval of length `len` inside `[-u, u]`: `B = lagrangeB u (len / 2)`. -/
noncomputable def meshB (u len : ℝ) : ℝ := lagrangeB u (len / 2)

/-- The node density `γ`: small enough that `l = ⌊γ M⌋ ≤ n len / 4` for `M ≤ π n` and
`γ log B ≤ 1/2`. -/
noncomputable def meshγ (u len : ℝ) : ℝ :=
  min (len / (4 * Real.pi)) (1 / (2 * (Real.log (meshB u len) + 1)))

/-- The decay rate kept by one Lagrange step. -/
noncomputable def meshθ (u len : ℝ) : ℝ := lagrangeθ (meshγ u len)

/-- The constant lost by one Lagrange step. -/
noncomputable def meshK (u len : ℝ) : ℝ := meshB u len + 3

theorem one_le_meshB (u len : ℝ) : 1 ≤ meshB u len := one_le_lagrangeB _ _

theorem one_le_meshK (u len : ℝ) : 1 ≤ meshK u len := by
  have := one_le_meshB u len; unfold meshK; linarith

theorem meshγ_pos {u len : ℝ} (hlen : 0 < len) : 0 < meshγ u len := by
  have := Real.log_nonneg (one_le_meshB u len)
  unfold meshγ; exact lt_min (by positivity) (by positivity)

theorem meshθ_pos {u len : ℝ} (hlen : 0 < len) : 0 < meshθ u len := lagrangeθ_pos (meshγ_pos hlen)

theorem meshθ_le_one (u len : ℝ) : meshθ u len ≤ 1 := by
  unfold meshθ lagrangeθ; exact (min_le_left _ _).trans (by norm_num)

theorem meshγ_mul_log_le (u len : ℝ) : meshγ u len * Real.log (lagrangeB u (len / 2)) ≤ 1 / 2 := by
  have hL := Real.log_nonneg (one_le_meshB u len)
  have h1 : meshγ u len ≤ 1 / (2 * (Real.log (meshB u len) + 1)) := min_le_right _ _
  have h2 : 0 < 2 * (Real.log (meshB u len) + 1) := by positivity
  calc meshγ u len * Real.log (lagrangeB u (len / 2))
      ≤ 1 / (2 * (Real.log (meshB u len) + 1)) * Real.log (meshB u len) :=
        mul_le_mul_of_nonneg_right h1 hL
    _ ≤ 1 / 2 := by rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ h2]; linarith

/-- Mesh nodes: `l` points of `n⁻¹ ℤ` in `[α, α + len]` with spacing at least `(len / 2) / l`, as
long as `4 l ≤ n len` (Qiu: "choose `l` mesh nodes there with spacing at least `c₂ / l`, by
rounding equally spaced interior nodes"). -/
theorem exists_mesh_nodes {α len : ℝ} (hlen : 0 < len) {n l : ℕ} (hl : 1 ≤ l)
    (hln : 4 * l ≤ n * len) :
    ∃ m : Fin l → ℤ, (∀ k, α ≤ (m k : ℝ) / n ∧ (m k : ℝ) / n ≤ α + len) ∧
      ∀ i j, i ≠ j → (len / 2) / l ≤ |(m i : ℝ) / n - (m j : ℝ) / n| := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hn0 : (0 : ℝ) < n := by
    by_contra h; push Not at h; nlinarith
  set h := len / l with hh
  have hh0 : 0 < h := by positivity
  have hinv : 1 / (n : ℝ) ≤ h / 4 := by
    rw [hh, div_le_iff₀ hn0]; rw [div_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  set c : Fin l → ℝ := fun k => α + ((k : ℝ) + 1 / 2) * h
  refine ⟨fun k => ⌈n * c k⌉, fun k => ?_, fun i j hij => ?_⟩
  · have h1 : (n : ℝ) * c k ≤ ⌈n * c k⌉ := Int.le_ceil _
    have h2 : (⌈n * c k⌉ : ℝ) < n * c k + 1 := Int.ceil_lt_add_one _
    have hk : (k : ℝ) + 1 ≤ l := by exact_mod_cast k.isLt
    have hk0 : (0 : ℝ) ≤ k := by positivity
    have hlen' : len = l * h := by rw [hh]; field_simp
    have hck : c k = α + ((k : ℝ) + 1 / 2) * h := rfl
    have hp : 0 ≤ (n : ℝ) * (((k : ℝ) + 1 / 2) * h) := by positivity
    have hq : (n : ℝ) * (((k : ℝ) + 3 / 4) * h) ≤ n * (l * h) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hh0.le) hn0.le
    have h4 : (n : ℝ) * (h / 4) ≥ 1 := by rw [ge_iff_le, ← div_le_iff₀' hn0]; exact hinv
    dsimp only
    rw [hck] at h1 h2
    constructor
    · rw [le_div_iff₀ hn0]; nlinarith
    · rw [div_le_iff₀ hn0]; nlinarith
  · have key : ∀ k : Fin l, |(⌈n * c k⌉ : ℝ) / n - c k| ≤ h / 4 := fun k => by
      have h1 : (n : ℝ) * c k ≤ ⌈n * c k⌉ := Int.le_ceil _
      have h2 : (⌈n * c k⌉ : ℝ) < n * c k + 1 := Int.ceil_lt_add_one _
      rw [abs_le]; constructor
      · rw [le_sub_iff_add_le, le_div_iff₀ hn0]; nlinarith
      · rw [sub_le_iff_le_add, div_le_iff₀ hn0]
        have : (n : ℝ) * (h / 4) ≥ 1 := by rw [ge_iff_le, ← div_le_iff₀' hn0]; exact hinv
        nlinarith
    have hc : h ≤ |c i - c j| := by
      have hne : (i : ℝ) ≠ j := by exact_mod_cast Fin.val_injective.ne hij
      have : 1 ≤ |(i : ℝ) - j| := by
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have : (i : ℕ) + 1 ≤ j := by exact_mod_cast hlt
          rw [abs_sub_comm, abs_of_pos (by linarith)]
          have : ((i : ℕ) : ℝ) + 1 ≤ j := by exact_mod_cast this
          linarith
        · have : (j : ℕ) + 1 ≤ i := by exact_mod_cast hlt
          rw [abs_of_pos (by linarith)]
          have : ((j : ℕ) : ℝ) + 1 ≤ i := by exact_mod_cast this
          linarith
      have : c i - c j = ((i : ℝ) - j) * h := by simp only [c]; ring
      rw [this, abs_mul, abs_of_pos hh0]; nlinarith
    have hi := key i; have hj := key j
    have htri : |c i - c j| ≤ |(⌈n * c i⌉ : ℝ) / n - (⌈n * c j⌉ : ℝ) / n| + h / 4 + h / 4 := by
      calc |c i - c j| = |((⌈n * c i⌉ : ℝ) / n - (⌈n * c j⌉ : ℝ) / n)
            - ((⌈n * c i⌉ : ℝ) / n - c i) + ((⌈n * c j⌉ : ℝ) / n - c j)| := by ring_nf
        _ ≤ _ := by
          refine (abs_add_le _ _).trans ?_
          refine add_le_add ((abs_sub _ _).trans (add_le_add le_rfl hi)) hj
    have : len / 2 / l = h / 2 := by rw [hh]; ring
    rw [this]; linarith

/-- **One Lagrange step on the mesh** (Qiu: "Suppose `f` is bounded by a fixed constant on
`|z| ≤ 8u`, holomorphic there, and is bounded by `C e^{-M}` on the mesh in `I_j`, where
`0 ≤ M ≤ π n` … gives a bound `C' e^{-θ M}`"). Here `I_j ⊇ [α, α + len]`, the mesh is `n⁻¹ ℤ`
and `n len ≥ 4`; `θ = meshθ u len`, `C' = C · meshK u len`. -/
theorem norm_le_of_mesh {u len α C M : ℝ} {n : ℕ} (hu : 0 < u) (hlen : 0 < len) (hα : -u ≤ α)
    (hαlen : α + len ≤ u) (hn : 4 ≤ n * len) (hM0 : 0 ≤ M) (hMn : M ≤ Real.pi * n)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (closedBall 0 (8 * u)))
    (hC : ∀ z ∈ closedBall (0 : ℂ) (8 * u), ‖f z‖ ≤ C)
    (hnode : ∀ m : ℤ, α ≤ (m : ℝ) / n → (m : ℝ) / n ≤ α + len →
      ‖f (((m : ℝ) / n : ℝ) : ℂ)‖ ≤ C * Real.exp (-M)) :
    ‖f 0‖ ≤ C * meshK u len * Real.exp (-(meshθ u len * M)) := by
  set γ := meshγ u len
  have hγ : 0 < γ := meshγ_pos hlen
  set l := max 1 ⌊γ * M⌋₊ with hl
  have hl1 : 1 ≤ l := le_max_left _ _
  have hγM : γ * M ≤ n * len / 4 := by
    have : γ ≤ len / (4 * Real.pi) := min_le_left _ _
    calc γ * M ≤ len / (4 * Real.pi) * (Real.pi * n) :=
          mul_le_mul this hMn hM0 (by positivity)
      _ = n * len / 4 := by field_simp
  have hln : 4 * (l : ℝ) ≤ n * len := by
    rcases le_total 1 ⌊γ * M⌋₊ with h | h
    · have : (l : ℝ) = ⌊γ * M⌋₊ := by rw [hl, max_eq_right h]
      rw [this]; linarith [Nat.floor_le (mul_nonneg hγ.le hM0)]
    · have : (l : ℝ) = 1 := by rw [hl, max_eq_left h]; simp
      rw [this]; linarith
  obtain ⟨m, hm, hsp⟩ := exists_mesh_nodes (α := α) hlen hl1 hln
  have := norm_le_exp_neg (c := 0) hu (by positivity : (0 : ℝ) < len / 2) hM0 hγ
    (meshγ_mul_log_le u len) hf hC hl (fun k => (m k : ℝ) / n)
    (fun k => abs_le.2 ⟨by linarith [(hm k).1], by linarith [(hm k).2]⟩) hsp
    (fun k => by rw [zero_add]; exact hnode (m k) (hm k).1 (hm k).2)
  simpa [meshK, meshB, meshθ] using this

/-- A point of the mesh `n⁻¹ ℤ`. -/
def IsMesh (n : ℕ) (x : ℝ) : Prop := ∃ m : ℤ, x = m / n

theorem isMesh_zero (n : ℕ) : IsMesh n 0 := ⟨0, by simp⟩

/-- **The Lagrange step applied successively over `J` parameters** (Qiu: "Apply this
successively in reverse order, always keeping the remaining parameters on their real meshes").
`G` is a function of `J` real shift parameters. Each one-parameter slice through a mesh point of
`[-u, u]^J` extends holomorphically to `|z| ≤ 8u`, bounded by `C` there; on the mesh points of the
box `∏ [α_j, α_j + len]` the function is at most `C e^{-M}`. Then
`‖G 0‖ ≤ C K^J e^{-θ^J M}` with `K = meshK u len`, `θ = meshθ u len`. -/
theorem norm_le_of_mesh_iter {J n : ℕ} {u len C M : ℝ} (α : Fin J → ℝ) (hu : 0 < u)
    (hlen : 0 < len) (hα : ∀ j, -u ≤ α j) (hαlen : ∀ j, α j + len ≤ u) (hn : 4 ≤ n * len)
    (hM0 : 0 ≤ M) (hMn : M ≤ Real.pi * n) (G : (Fin J → ℝ) → ℂ)
    (hslice : ∀ (j : Fin J) (p : Fin J → ℝ), (∀ i, IsMesh n (p i) ∧ |p i| ≤ u) →
      ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (closedBall 0 (8 * u)) ∧
        (∀ z ∈ closedBall (0 : ℂ) (8 * u), ‖f z‖ ≤ C) ∧
        ∀ m : ℤ, |(m : ℝ) / n| ≤ u →
          f (((m : ℝ) / n : ℝ) : ℂ) = G (Function.update p j ((m : ℝ) / n)))
    (hsmall : ∀ p : Fin J → ℝ, (∀ i, IsMesh n (p i) ∧ α i ≤ p i ∧ p i ≤ α i + len) →
      ‖G p‖ ≤ C * Real.exp (-M)) :
    ‖G 0‖ ≤ C * meshK u len ^ J * Real.exp (-(meshθ u len ^ J * M)) := by
  set K := meshK u len
  set θ := meshθ u len
  have hK1 : 1 ≤ K := one_le_meshK u len
  have hθ0 : 0 < θ := meshθ_pos hlen
  have hθ1 : θ ≤ 1 := meshθ_le_one u len
  -- `C ≥ 0` (or there is nothing to prove when `J = 0`)
  have claim : ∀ k ≤ J, ∀ p : Fin J → ℝ, (∀ i : Fin J, IsMesh n (p i) ∧
      ((i : ℕ) < k → p i = 0) ∧ (k ≤ i → α i ≤ p i ∧ p i ≤ α i + len)) →
      ‖G p‖ ≤ C * K ^ k * Real.exp (-(θ ^ k * M)) := by
    intro k
    induction k with
    | zero =>
      intro _ p hp
      simpa using hsmall p fun i => ⟨(hp i).1, ((hp i).2.2 (Nat.zero_le _)).1,
        ((hp i).2.2 (Nat.zero_le _)).2⟩
    | succ k ih =>
      intro hk p hp
      set j : Fin J := ⟨k, hk⟩
      have hpu : ∀ i, IsMesh n (p i) ∧ |p i| ≤ u := fun i => by
        refine ⟨(hp i).1, ?_⟩
        rcases lt_or_ge (i : ℕ) (k + 1) with h | h
        · rw [(hp i).2.1 h]; simp [hu.le]
        · obtain ⟨h1, h2⟩ := (hp i).2.2 h
          exact abs_le.2 ⟨by linarith [hα i], by linarith [hαlen i, hlen]⟩
      obtain ⟨f, hf, hfC, hfG⟩ := hslice j p hpu
      have hC0 : 0 ≤ C := (norm_nonneg _).trans (hfC 0 (mem_closedBall_self (by positivity)))
      have hθk : θ ^ k ≤ 1 := pow_le_one₀ hθ0.le hθ1
      have hM' : θ ^ k * M ≤ Real.pi * n :=
        (mul_le_of_le_one_left hM0 hθk).trans hMn
      have hKk : 1 ≤ K ^ k := one_le_pow₀ hK1
      have step := norm_le_of_mesh (C := C * K ^ k) (M := θ ^ k * M) (α := α j) hu hlen (hα j)
        (hαlen j) hn (by positivity) hM' hf
        (fun z hz => (hfC z hz).trans (le_mul_of_one_le_right hC0 hKk))
        (fun m h1 h2 => by
          rw [hfG m (abs_le.2 ⟨by linarith [hα j], by linarith [hαlen j]⟩)]
          refine ih (Nat.le_of_succ_le hk) _ fun i => ?_
          by_cases hij : i = j
          · subst hij
            simp only [Function.update_self]
            exact ⟨⟨m, rfl⟩, fun h => absurd h (lt_irrefl _), fun _ => ⟨h1, h2⟩⟩
          · rw [Function.update_of_ne hij]
            have hik : (i : ℕ) ≠ k := fun h => hij (Fin.ext h)
            refine ⟨(hp i).1, fun h => (hp i).2.1 (Nat.lt_succ_of_lt h), fun h => ?_⟩
            exact (hp i).2.2 (lt_of_le_of_ne h (Ne.symm hik)))
      have hf0 : f 0 = G p := by
        have := hfG 0 (by simp [hu.le])
        simp only [Int.cast_zero, zero_div, Complex.ofReal_zero] at this
        rw [this]
        have hpj : p j = 0 := (hp j).2.1 (Nat.lt_succ_self k)
        rw [← hpj, Function.update_eq_self]
      change ‖f 0‖ ≤ C * K ^ k * K * Real.exp (-(θ * (θ ^ k * M))) at step
      rw [← hf0]
      refine step.trans (le_of_eq ?_)
      rw [pow_succ, pow_succ]; ring_nf
  have := claim J le_rfl 0 fun i => ⟨isMesh_zero n, fun _ => rfl,
    fun h => absurd i.isLt (not_lt.2 h)⟩
  simpa using this

end MeshLagrange

end StatMech.Ising.Scaling.TransferDecay
