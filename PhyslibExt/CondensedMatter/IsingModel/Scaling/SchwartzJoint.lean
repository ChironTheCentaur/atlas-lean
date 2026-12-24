/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.SchwartzDensity

/-!
# Joint Tests: Products, Permutations, and the Pairing

For Schwartz functions `F` on `E^m` and `G` on `E^n`, `appendS F G` is the Schwartz function
`(x, y) ↦ F x * G y` on `E^(m + n)`, with the bound `schwartzNorm_appendS_le`. A continuous linear
functional `S` on the Schwartz space of `E^(m + n)` gives a bilinear form `S (appendS F G)`, which
is continuous in `(F, G)` (`continuous_appendS`). `permS σ` permutes the variables.
-/

@[expose] public section

namespace StatMech.SchwartzKernel

open Filter Topology SchwartzMap Finset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k m n : ℕ}

/-! ## The product of two joint tests -/

/-- The first `m` variables. -/
noncomputable def headL (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (m n : ℕ) :
    (Fin (m + n) → E) →L[ℝ] (Fin m → E) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => E)
    (Fin.castAdd n i)

/-- The last `n` variables. -/
noncomputable def tailL (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (m n : ℕ) :
    (Fin (m + n) → E) →L[ℝ] (Fin n → E) :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => E)
    (Fin.natAdd m j)

lemma headL_apply (x : Fin (m + n) → E) (i : Fin m) : headL E m n x i = x (Fin.castAdd n i) := rfl

lemma tailL_apply (x : Fin (m + n) → E) (j : Fin n) : tailL E m n x j = x (Fin.natAdd m j) := rfl

lemma norm_headL_le : ‖headL E m n‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm x _

lemma norm_tailL_le : ‖tailL E m n‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm x _

lemma norm_le_head_tail (x : Fin (m + n) → E) :
    ‖x‖ ≤ (1 + ‖headL E m n x‖) * (1 + ‖tailL E m n x‖) := by
  have h1 := norm_nonneg (headL E m n x)
  have h2 := norm_nonneg (tailL E m n x)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · have := norm_le_pi_norm (headL E m n x) i
    rw [headL_apply] at this
    nlinarith
  · have := norm_le_pi_norm (tailL E m n x) j
    rw [tailL_apply] at this
    nlinarith

lemma norm_iteratedFDeriv_comp_contraction_le {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] (F : 𝓢(W, ℝ)) {L : V →L[ℝ] W}
    (hL : ‖L‖ ≤ 1) (j : ℕ) (x : V) :
    ‖iteratedFDeriv ℝ j (fun x => F (L x)) x‖ ≤ ‖iteratedFDeriv ℝ j F (L x)‖ := by
  have h1 : iteratedFDeriv ℝ j (F ∘ L) x =
      (iteratedFDeriv ℝ j F (L x)).compContinuousLinearMap fun _ => L :=
    L.iteratedFDeriv_comp_right (F.smooth j) x le_rfl
  change ‖iteratedFDeriv ℝ j (F ∘ L) x‖ ≤ _
  rw [h1]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  exact mul_le_of_le_one_right (norm_nonneg _)
    (prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => hL)

lemma contDiff_headL (F : 𝓢(Fin m → E, ℝ)) (j : ℕ) : ContDiff ℝ j fun x => F (headL E m n x) :=
  (F.smooth j).comp (headL E m n).contDiff

lemma contDiff_tailL (G : 𝓢(Fin n → E, ℝ)) (j : ℕ) : ContDiff ℝ j fun x => G (tailL E m n x) :=
  (G.smooth j).comp (tailL E m n).contDiff

lemma append_decay (F : 𝓢(Fin m → E, ℝ)) (G : 𝓢(Fin n → E, ℝ)) {p j q : ℕ} (hp : p ≤ q)
    (hj : j ≤ q) (x : Fin (m + n) → E) :
    ‖x‖ ^ p * ‖iteratedFDeriv ℝ j (fun x => F (headL E m n x) * G (tailL E m n x)) x‖ ≤
      2 ^ q * ((2 ^ q * schwartzNorm q F) * (2 ^ q * schwartzNorm q G)) := by
  set a := headL E m n x
  set b := tailL E m n x
  have hF := schwartzNorm_nonneg q F
  have hG := schwartzNorm_nonneg q G
  have h1 : ‖x‖ ^ p ≤ (1 + ‖a‖) ^ q * (1 + ‖b‖) ^ q := by
    have h0 : 1 ≤ (1 + ‖a‖) * (1 + ‖b‖) :=
      one_le_mul_of_one_le_of_one_le (by linarith [norm_nonneg a]) (by linarith [norm_nonneg b])
    rw [← mul_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_le_head_tail x) p).trans
      (pow_le_pow_right₀ h0 hp)
  have h2 := norm_iteratedFDeriv_mul_le (contDiff_headL (n := n) F j) (contDiff_tailL (m := m) G j)
    x (n := j) le_rfl
  calc _ ≤ (1 + ‖a‖) ^ q * (1 + ‖b‖) ^ q * ∑ i ∈ range (j + 1), (j.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i (fun x => F (headL E m n x)) x‖ *
          ‖iteratedFDeriv ℝ (j - i) (fun x => G (tailL E m n x)) x‖ :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ ≤ ∑ i ∈ range (j + 1), (j.choose i : ℝ) *
        ((2 ^ q * schwartzNorm q F) * (2 ^ q * schwartzNorm q G)) := by
        rw [mul_sum]
        refine sum_le_sum fun i hi => ?_
        have hi' : i ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hi)
        have b1 := (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_comp_contraction_le F
          (norm_headL_le (n := n)) i x) (by positivity : 0 ≤ (1 + ‖a‖) ^ q)).trans
          (one_add_pow_mul_le F (hi'.trans hj) a)
        have b2 := (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_comp_contraction_le G
          (norm_tailL_le (m := m)) (j - i) x) (by positivity : 0 ≤ (1 + ‖b‖) ^ q)).trans
          (one_add_pow_mul_le G ((Nat.sub_le j i).trans hj) b)
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (mul_le_mul b1 b2 (by positivity)
          (by positivity)) (Nat.cast_nonneg (j.choose i)))
        ring
    _ = 2 ^ j * ((2 ^ q * schwartzNorm q F) * (2 ^ q * schwartzNorm q G)) := by
        rw [← sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose j
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hj) (by positivity)

/-- The product `(x, y) ↦ F x * G y`. -/
noncomputable def appendS (F : 𝓢(Fin m → E, ℝ)) (G : 𝓢(Fin n → E, ℝ)) : 𝓢(Fin (m + n) → E, ℝ) where
  toFun x := F (headL E m n x) * G (tailL E m n x)
  smooth' := contDiff_infty.mpr fun j => (contDiff_headL F j).mul (contDiff_tailL G j)
  decay' p j := ⟨_, append_decay F G (le_max_left p j) (le_max_right p j)⟩

lemma appendS_apply (F : 𝓢(Fin m → E, ℝ)) (G : 𝓢(Fin n → E, ℝ)) (x : Fin (m + n) → E) :
    appendS F G x = F (fun i => x (Fin.castAdd n i)) * G (fun j => x (Fin.natAdd m j)) := rfl

lemma schwartzNorm_appendS_le (F : 𝓢(Fin m → E, ℝ)) (G : 𝓢(Fin n → E, ℝ)) (q : ℕ) :
    schwartzNorm q (appendS F G) ≤ 8 ^ q * schwartzNorm q F * schwartzNorm q G := by
  have hF := schwartzNorm_nonneg q F
  have hG := schwartzNorm_nonneg q G
  refine schwartzNorm_le (by positivity) fun i hi j hj x => (append_decay F G hi hj x).trans_eq ?_
  rw [show (8 : ℝ) = 2 * 2 * 2 by norm_num, mul_pow, mul_pow]; ring

lemma appendS_add_left (F F' : 𝓢(Fin m → E, ℝ)) (G : 𝓢(Fin n → E, ℝ)) :
    appendS (F + F') G = appendS F G + appendS F' G := by
  ext x; exact add_mul _ _ _

lemma appendS_smul_left (r : ℝ) (F : 𝓢(Fin m → E, ℝ)) (G : 𝓢(Fin n → E, ℝ)) :
    appendS (r • F) G = r • appendS F G := by
  ext x; exact mul_assoc _ _ _

lemma appendS_add_right (F : 𝓢(Fin m → E, ℝ)) (G G' : 𝓢(Fin n → E, ℝ)) :
    appendS F (G + G') = appendS F G + appendS F G' := by
  ext x; exact mul_add _ _ _

lemma appendS_smul_right (r : ℝ) (F : 𝓢(Fin m → E, ℝ)) (G : 𝓢(Fin n → E, ℝ)) :
    appendS F (r • G) = r • appendS F G := by
  ext x; exact mul_left_comm _ _ _

/-- `appendS` as a bilinear map. -/
noncomputable def appendB : 𝓢(Fin m → E, ℝ) →ₗ[ℝ] 𝓢(Fin n → E, ℝ) →ₗ[ℝ] 𝓢(Fin (m + n) → E, ℝ) :=
  LinearMap.mk₂ ℝ appendS appendS_add_left appendS_smul_left appendS_add_right appendS_smul_right

lemma appendB_apply (F : 𝓢(Fin m → E, ℝ)) (G : 𝓢(Fin n → E, ℝ)) : appendB F G = appendS F G := rfl

/-- On products of tests, `appendS` appends the two lists. -/
lemma appendS_tensorS (f : Fin m → 𝓢(E, ℝ)) (g : Fin n → 𝓢(E, ℝ)) :
    appendS (tensorS f) (tensorS g) = tensorS (Fin.append f g) := by
  ext x
  rw [appendS_apply, tensorS_apply, tensorS_apply, tensorS_apply, Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]

/-- **The bilinear form of a functional is continuous in both variables together.** -/
theorem continuous_appendS (S : 𝓢(Fin (m + n) → E, ℝ) →L[ℝ] ℝ) :
    Continuous fun p : 𝓢(Fin m → E, ℝ) × 𝓢(Fin n → E, ℝ) => S (appendS p.1 p.2) := by
  obtain ⟨q, C, hC, hS⟩ := exists_schwartzNorm_bound S
  have hb : ∀ (F : 𝓢(Fin m → E, ℝ)) (G : 𝓢(Fin n → E, ℝ)),
      ‖S (appendS F G)‖ ≤ C * (8 ^ q * ‖jetCLM q F‖ * ‖jetCLM q G‖) := fun F G => by
    refine (hS _).trans (mul_le_mul_of_nonneg_left ((schwartzNorm_appendS_le F G q).trans ?_) hC)
    have h1 := schwartzNorm_le_norm_jetCLM q F
    have h2 := schwartzNorm_le_norm_jetCLM q G
    have h3 := schwartzNorm_nonneg q G
    gcongr
  refine continuous_iff_continuousAt.mpr fun p₀ => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have hlim : Tendsto (fun p : 𝓢(Fin m → E, ℝ) × 𝓢(Fin n → E, ℝ) =>
      C * (8 ^ q * ‖jetCLM q (p.1 - p₀.1)‖ * ‖jetCLM q p.2‖) +
        C * (8 ^ q * ‖jetCLM q p₀.1‖ * ‖jetCLM q (p.2 - p₀.2)‖)) (𝓝 p₀) (𝓝 0) := by
    have : Continuous fun p : 𝓢(Fin m → E, ℝ) × 𝓢(Fin n → E, ℝ) =>
      C * (8 ^ q * ‖jetCLM q (p.1 - p₀.1)‖ * ‖jetCLM q p.2‖) +
        C * (8 ^ q * ‖jetCLM q p₀.1‖ * ‖jetCLM q (p.2 - p₀.2)‖) := by
      have c1 : Continuous fun p : 𝓢(Fin m → E, ℝ) × 𝓢(Fin n → E, ℝ) => jetCLM q (p.1 - p₀.1) :=
        (jetCLM q).continuous.comp (continuous_fst.sub continuous_const)
      have c2 : Continuous fun p : 𝓢(Fin m → E, ℝ) × 𝓢(Fin n → E, ℝ) => jetCLM q p.2 :=
        (jetCLM q).continuous.comp continuous_snd
      have c3 : Continuous fun p : 𝓢(Fin m → E, ℝ) × 𝓢(Fin n → E, ℝ) => jetCLM q (p.2 - p₀.2) :=
        (jetCLM q).continuous.comp (continuous_snd.sub continuous_const)
      fun_prop
    simpa using this.tendsto p₀
  refine squeeze_zero (fun _ => norm_nonneg _) (fun p => ?_) hlim
  have e : S (appendS p.1 p.2) - S (appendS p₀.1 p₀.2) =
      S (appendS (p.1 - p₀.1) p.2) + S (appendS p₀.1 (p.2 - p₀.2)) := by
    simp only [← appendB_apply, map_sub, LinearMap.sub_apply]
    ring
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add (hb _ _) (hb _ _))

/-! ## Permutations -/

/-- The permutation `F ↦ F (x ∘ σ)` of the variables. -/
noncomputable def permS (σ : Equiv.Perm (Fin k)) : 𝓢(Fin k → E, ℝ) →L[ℝ] 𝓢(Fin k → E, ℝ) :=
  compCLMOfContinuousLinearEquiv ℝ
    { LinearEquiv.funCongrLeft ℝ E σ with
      continuous_toFun := continuous_pi fun i => continuous_apply (σ i)
      continuous_invFun := continuous_pi fun i => continuous_apply (σ.symm i) }

lemma permS_apply (σ : Equiv.Perm (Fin k)) (F : 𝓢(Fin k → E, ℝ)) (x : Fin k → E) :
    permS σ F x = F fun i => x (σ i) := rfl

lemma permS_tensorS (σ : Equiv.Perm (Fin k)) (f : Fin k → 𝓢(E, ℝ)) :
    permS σ (tensorS f) = tensorS fun i => f (σ.symm i) := by
  ext x
  rw [permS_apply, tensorS_apply, tensorS_apply]
  exact Fintype.prod_equiv σ _ _ fun i => by rw [Equiv.symm_apply_apply]

end StatMech.SchwartzKernel
