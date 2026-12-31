/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.LensJetSign3D

/-!
# Jets at the sphere: symmetry and tangential vanishing (`BR-NL` rung `A1b-T`, part 1)

Tools for the induction of br-nl/a1/A1B_PAPER.md that turns the sign step (`LensJetSign3D`)
into the vanishing of every jet of `q = G - g₁` on `S_R`:

* `iteratedFDeriv_comp_perm_of_contDiffOn`: the iterated derivatives of a `C^∞` map on an open
  set are symmetric. Mathlib has this only for analytic maps (`ContDiffAt.iteratedFDeriv_comp_perm`,
  smoothness `ω`); here it follows from the symmetry of second derivatives
  (`ContDiffAt.isSymmSndFDerivAt`) by induction over transpositions.
* `fderiv_tangent_eq_zero`: a map vanishing on `S_R` has zero derivative along `T_p S_R`.
* `multilinear_eq_zero_of_normal`: a symmetric multilinear map that vanishes when its first
  argument is tangent, and at `(n, …, n)`, is zero. So the `k`-jet of `q` at `p ∈ S_R` is fixed
  by its pure normal part once the lower jets vanish on `S_R`.

Not new mathematics.
-/

open Set Filter Topology Equiv
open scoped ContDiff

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.LensJetFlat3D

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

section Symmetry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {f : E → F} {U : Set E}

lemma contDiffAt_iteratedFDeriv_of_contDiffOn (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (m : ℕ)
    {x : E} (hx : x ∈ U) : ContDiffAt ℝ ∞ (iteratedFDeriv ℝ m f) x :=
  (hf.contDiffAt (hU.mem_nhds hx)).iteratedFDeriv_right (by simp)

lemma contDiffAt_iteratedFDeriv_apply (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (m : ℕ)
    {x : E} (hx : x ∈ U) (w : Fin m → E) :
    ContDiffAt ℝ ∞ (fun y => iteratedFDeriv ℝ m f y w) x :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => E) F w).contDiff.contDiffAt.comp x
    (contDiffAt_iteratedFDeriv_of_contDiffOn hU hf m hx)

lemma iteratedFDeriv_succ_eq_fderiv_apply (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) {m : ℕ}
    {x : E} (hx : x ∈ U) (v : Fin (m + 1) → E) :
    iteratedFDeriv ℝ (m + 1) f x v =
      fderiv ℝ (fun y => iteratedFDeriv ℝ m f y (Fin.tail v)) x (v 0) :=
  ((contDiffAt_iteratedFDeriv_of_contDiffOn hU hf m hx).differentiableAt
    (by simp)).iteratedFDeriv_succ_apply_left'

/-- **Symmetry of the iterated derivatives of a `C^∞` map on an open set.** Mathlib has this for
analytic maps (`ContDiffAt.iteratedFDeriv_comp_perm`, `ω`); here it is proved for `C^∞` from the
symmetry of second derivatives, by induction over transpositions. -/
theorem iteratedFDeriv_comp_perm_of_contDiffOn (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    ∀ (n : ℕ), ∀ x ∈ U, ∀ (v : Fin n → E) (σ : Perm (Fin n)),
      iteratedFDeriv ℝ n f x (v ∘ σ) = iteratedFDeriv ℝ n f x v := by
  intro n
  induction n with
  | zero => intro x _ v σ; congr 1; funext i; exact i.elim0
  | succ m ih =>
    intro x hx v σ
    -- P σ : invariance at every point of U
    let P : Perm (Fin (m + 1)) → Prop := fun σ =>
      ∀ x ∈ U, ∀ v : Fin (m + 1) → E, iteratedFDeriv ℝ (m + 1) f x (v ∘ σ) =
        iteratedFDeriv ℝ (m + 1) f x v
    -- lifted swaps: both indices nonzero
    have hlift : ∀ i j : Fin m, P (swap i.succ j.succ) := by
      intro i j x hx v
      rw [iteratedFDeriv_succ_eq_fderiv_apply hU hf hx,
        iteratedFDeriv_succ_eq_fderiv_apply hU hf hx]
      have h0 : (v ∘ swap i.succ j.succ) 0 = v 0 := by
        simp [swap_apply_of_ne_of_ne (Fin.succ_ne_zero i).symm (Fin.succ_ne_zero j).symm]
      have ht : Fin.tail (v ∘ swap i.succ j.succ) = Fin.tail v ∘ swap i j := by
        funext k
        simp only [Fin.tail, Function.comp_apply]
        congr 1
        rw [swap_apply_def, swap_apply_def]
        split_ifs <;> simp_all [Fin.succ_inj]
      rw [h0, ht]
      have hev : (fun y => iteratedFDeriv ℝ m f y (Fin.tail v ∘ swap i j)) =ᶠ[𝓝 x]
          fun y => iteratedFDeriv ℝ m f y (Fin.tail v) :=
        Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => ih y hy _ _
      rw [hev.fderiv_eq]
    -- composition
    have hmul : ∀ σ τ, P σ → P τ → P (σ * τ) := fun σ τ hσ hτ x hx v => by
      have : v ∘ ⇑(σ * τ) = (v ∘ σ) ∘ τ := by funext i; simp
      rw [this, hτ x hx, hσ x hx]
    rcases m with _ | k
    · have : σ = 1 := by ext i; simp [Fin.fin_one_eq_zero]
      subst this; rfl
    -- swap 0 1
    have h01 : P (swap 0 1) := by
      intro x hx v
      have hrep : ∀ u : Fin (k + 2) → E, iteratedFDeriv ℝ (k + 2) f x u =
          fderiv ℝ (fderiv ℝ (fun z => iteratedFDeriv ℝ k f z (Fin.tail (Fin.tail u)))) x
            (u 0) (u 1) := by
        intro u
        rw [iteratedFDeriv_succ_eq_fderiv_apply hU hf hx]
        have hev : (fun y => iteratedFDeriv ℝ (k + 1) f y (Fin.tail u)) =ᶠ[𝓝 x]
            fun y => fderiv ℝ (fun z => iteratedFDeriv ℝ k f z (Fin.tail (Fin.tail u))) y (u 1) :=
          Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy =>
            iteratedFDeriv_succ_eq_fderiv_apply hU hf hy (Fin.tail u)
        rw [hev.fderiv_eq]
        have hd : DifferentiableAt ℝ
            (fderiv ℝ (fun z => iteratedFDeriv ℝ k f z (Fin.tail (Fin.tail u)))) x :=
          ((contDiffAt_iteratedFDeriv_apply hU hf k hx _).fderiv_right (m := 1)
            (by simp)).differentiableAt (by simp)
        rw [fderiv_clm_apply hd (differentiableAt_const _)]
        simp
      have htt : Fin.tail (Fin.tail (v ∘ swap 0 1)) = Fin.tail (Fin.tail v) := by
        funext i
        simp only [Fin.tail, Function.comp_apply]
        rw [swap_apply_of_ne_of_ne] <;> simp [Fin.ext_iff]
      rw [hrep, hrep, htt]
      have hs := (contDiffAt_iteratedFDeriv_apply hU hf k hx
        (Fin.tail (Fin.tail v))).isSymmSndFDerivAt (by simp)
      simp only [Function.comp_apply, swap_apply_left, swap_apply_right]
      exact hs _ _
    have hswap : ∀ a b : Fin (k + 2), P (swap a b) := by
      have h0j : ∀ j : Fin (k + 1), P (swap 0 j.succ) := by
        intro j
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · exact h01
        · have e : swap (0 : Fin (k + 2)) j'.succ.succ =
              swap 1 j'.succ.succ * swap 0 1 * swap 1 j'.succ.succ := by
            rw [swap_mul_swap_mul_swap (by simp) (Fin.succ_ne_zero _).symm, swap_comm]
          rw [e]
          have hl : P (swap 1 j'.succ.succ) := hlift 0 j'.succ
          exact hmul _ _ (hmul _ _ hl h01) hl
      intro a b
      rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩
      · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
        · rw [swap_self]; exact fun x _ v => rfl
        · exact h0j b'
      · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
        · rw [swap_comm]; exact h0j a'
        · exact hlift a' b'
    have hall : ∀ τ, P τ := fun τ =>
      Perm.swap_induction_on τ (fun x _ v => rfl) fun τ a b _ hτ => hmul _ _ (hswap a b) hτ
    exact hall σ x hx v

end Symmetry

/-- **Tangential derivatives vanish on the sphere**: if `ψ` is differentiable at `p ∈ S_R` and
vanishes on `S_R`, then `Dψ(p) t = 0` for `t ⊥ p`. Curve `s ↦ cos s • p + sin s • w` in `S_R`. -/
lemma fderiv_tangent_eq_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ψ : 𝔼 → F}
    {R : ℝ} (hR : 0 < R) (hψ0 : ∀ z : 𝔼, ‖z‖ = R → ψ z = 0) {p t : 𝔼} (hp : ‖p‖ = R)
    (ht : inner ℝ t p = 0) (hd : DifferentiableAt ℝ ψ p) : fderiv ℝ ψ p t = 0 := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
  have hnt : 0 < ‖t‖ := norm_pos_iff.2 ht0
  set w : 𝔼 := (R / ‖t‖) • t with hw
  have hwp : inner ℝ p w = 0 := by
    rw [hw, inner_smul_right, real_inner_comm, ht, mul_zero]
  have hwn : ‖w‖ = R := by
    rw [hw, norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp
  let c : ℝ → 𝔼 := fun s => Real.cos s • p + Real.sin s • w
  have hc : ∀ s, ‖c s‖ = R := by
    intro s
    have h2 : ‖c s‖ ^ 2 = R ^ 2 := by
      simp only [c]
      rw [norm_add_sq_real, inner_smul_left, inner_smul_right, hwp, norm_smul, norm_smul,
        hp, hwn, Real.norm_eq_abs, Real.norm_eq_abs]
      simp only [RCLike.conj_to_real, mul_zero, add_zero]
      nlinarith [Real.cos_sq_add_sin_sq s, sq_abs (Real.cos s), sq_abs (Real.sin s)]
    have := norm_nonneg (c s)
    nlinarith
  have hc0 : c 0 = p := by simp [c]
  have hcd : HasDerivAt c w 0 := by
    have h1 := (Real.hasDerivAt_cos 0).smul_const p
    have h2 := (Real.hasDerivAt_sin 0).smul_const w
    have h3 := h1.add h2
    simp only [Real.sin_zero, Real.cos_zero, neg_zero, zero_smul, one_smul, zero_add] at h3
    exact h3
  have hcomp : HasDerivAt (ψ ∘ c) (fderiv ℝ ψ p w) 0 := by
    have := (hc0 ▸ hd).hasFDerivAt.comp_hasDerivAt 0 hcd
    rwa [hc0] at this
  have hzero : HasDerivAt (ψ ∘ c) 0 0 := by
    have : (ψ ∘ c) = fun _ => (0 : F) := funext fun s => hψ0 _ (hc s)
    rw [this]; exact hasDerivAt_const _ _
  have hw0 : fderiv ℝ ψ p w = 0 := hcomp.unique hzero
  have : t = (‖t‖ / R) • w := by
    rw [hw, smul_smul]; field_simp; simp
  rw [this, map_smul, hw0, smul_zero]

/-- A symmetric multilinear map that vanishes as soon as its first argument is orthogonal to the
unit vector `n`, and vanishes at `(n, …, n)`, is zero. -/
lemma multilinear_eq_zero_of_normal {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) => 𝔼) F)
    (hsym : ∀ (v : Fin (k + 1) → 𝔼) (σ : Perm (Fin (k + 1))), M (v ∘ σ) = M v)
    {n : 𝔼} (hn : ‖n‖ = 1) (htan : ∀ v : Fin (k + 1) → 𝔼, inner ℝ (v 0) n = 0 → M v = 0)
    (hnn : M (fun _ => n) = 0) : M = 0 := by
  have hnn' : inner ℝ n n = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
  have slot : ∀ (v : Fin (k + 1) → 𝔼) (i : Fin (k + 1)),
      M v = inner ℝ (v i) n • M (Function.update v i n) := by
    intro v i
    set σ := swap (0 : Fin (k + 1)) i
    set u := v ∘ σ
    have hu0 : u 0 = v i := by simp [u, σ]
    set α : ℝ := inner ℝ (u 0) n
    set t : 𝔼 := u 0 - α • n
    have htn : inner ℝ t n = 0 := by
      simp only [t, inner_sub_left, inner_smul_left, hnn', RCLike.conj_to_real, α]; ring
    have hdec : u 0 = α • n + t := by simp [t]
    have hupd : Function.update u 0 n = Function.update v i n ∘ σ := by
      funext j
      simp only [Function.comp_apply, u]
      by_cases hj : j = 0
      · subst hj; simp [σ]
      · have : σ j ≠ i := by
          intro h; apply hj
          have := congrArg σ h
          simpa [σ, swap_apply_self] using this
        rw [Function.update_of_ne hj, Function.update_of_ne this]
        rfl
    calc M v = M u := (hsym v σ).symm
      _ = M (Function.update u 0 (α • n + t)) := by rw [← hdec, Function.update_eq_self]
      _ = α • M (Function.update u 0 n) + M (Function.update u 0 t) := by
          rw [M.map_update_add, M.map_update_smul]
      _ = α • M (Function.update u 0 n) := by
          rw [htan (Function.update u 0 t) (by simpa using htn), add_zero]
      _ = inner ℝ (v i) n • M (Function.update v i n) := by
          rw [hupd, hsym, ← hu0]
  ext v
  have key : ∀ s : Finset (Fin (k + 1)), M v =
      (∏ i ∈ s, (inner ℝ (v i) n : ℝ)) • M (fun j => if j ∈ s then n else v j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      have h := slot (fun j => if j ∈ s then n else v j) i
      have e1 : (if i ∈ s then n else v i) = v i := by simp [hi]
      have e2 : Function.update (fun j => if j ∈ s then n else v j) i n =
          fun j => if j ∈ insert i s then n else v j := by
        funext j
        by_cases hj : j = i
        · subst hj; simp
        · rw [Function.update_of_ne hj]; simp [Finset.mem_insert, hj]
      rw [e1, e2] at h
      rw [ih, h, smul_smul, Finset.prod_insert hi, mul_comm]
  have := key Finset.univ
  simp only [Finset.mem_univ, ite_true] at this
  rw [this, hnn, smul_zero]
  rfl

end MathlibExt.Analysis.Scattering.LensJetFlat3D
