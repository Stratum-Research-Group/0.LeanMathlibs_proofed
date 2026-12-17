import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.AdditivePolynomialOreCondition

open Set Polynomial

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords

section
variable {κ : Type*} [Field κ] (p : ℕ) {ι : Type*} [Fintype ι]

@[simp] lemma evalCharacter_zero_left (z : ι → κ) : evalCharacter p 0 z = 0 := by simp [evalCharacter]

lemma evalCharacter_add_left (χ ψ : ι → κ[X]) (z : ι → κ) : evalCharacter p (χ + ψ) z = evalCharacter p χ z + evalCharacter p ψ z := by
  simp [evalCharacter, evalAdditive_add_left, Finset.sum_add_distrib]

lemma evalCharacter_smul_left (c : κ) (χ : ι → κ[X]) (z : ι → κ) : evalCharacter p (c • χ) z = c * evalCharacter p χ z := by
  simp [evalCharacter, evalAdditive_smul_left, Finset.mul_sum]

lemma evalCharacter_single_left [DecidableEq ι] (i : ι) (a : κ[X]) (z : ι → κ) :
    evalCharacter p (Pi.single i a) z = evalAdditive p a (z i) := by
  rw [evalCharacter, Finset.sum_eq_single i] <;> simp +contextual

lemma evalCharacter_map {κ' : Type*} [Field κ'] (f : κ →+* κ') (χ : ι → κ[X]) (z : ι → κ) :
    evalCharacter p (fun i => (χ i).map f) (fun i => f (z i)) = f (evalCharacter p χ z) := by
  simp [evalCharacter, evalAdditive_map]

lemma apply_evalCharacter_of_coeffsMem {B : Set κ} {χ : ι → κ[X]} (h : ∀ i, CoeffsMem B (χ i)) {f : κ →+* κ}
    (hf : ∀ x ∈ B, f x = x) (z : ι → κ) : f (evalCharacter p χ z) = evalCharacter p χ fun i => f (z i) := by
  simp [evalCharacter, fun i => (h i).apply_evalAdditive p hf]

def annihilatorCharacters (C : Set (ι → κ)) : Submodule κ (ι → κ[X]) where
  carrier := {χ | ∀ c ∈ C, evalCharacter p χ c = 0}
  add_mem' ha hb c hc := by rw [evalCharacter_add_left, ha c hc, hb c hc, add_zero]
  zero_mem' c _ := evalCharacter_zero_left p c
  smul_mem' a χ h c hc := by rw [evalCharacter_smul_left, h c hc, mul_zero]

variable [hp : Fact p.Prime]

@[simp] lemma evalCharacter_zero_right (χ : ι → κ[X]) : evalCharacter p χ 0 = 0 := by simp [evalCharacter, evalAdditive_zero_right]

lemma evalCharacter_single_right [DecidableEq ι] (χ : ι → κ[X]) (i : ι) (t : κ) :
    evalCharacter p χ (Pi.single i t) = evalAdditive p (χ i) t := by
  rw [evalCharacter, Finset.sum_eq_single i] <;> simp +contextual [evalAdditive_zero_right]

lemma eq_zero_of_evalCharacter_eq_zero [Infinite κ] {χ : ι → κ[X]} (h : ∀ z, evalCharacter p χ z = 0) : χ = 0 := by
  classical
  exact funext fun i => eq_zero_of_evalAdditive_eq_zero p fun t => by rw [← evalCharacter_single_right, h]

variable [CharP κ p]

lemma evalCharacter_add_right (χ : ι → κ[X]) (x y : ι → κ) : evalCharacter p χ (x + y) = evalCharacter p χ x + evalCharacter p χ y := by
  simp [evalCharacter, evalAdditive_add_right, Finset.sum_add_distrib]

noncomputable def additivePolyVecAddHom (χ : ι → κ[X]) : (ι → κ) →+ κ :=
  AddMonoidHom.mk' (evalCharacter p χ) (evalCharacter_add_right p χ)

@[simp] lemma additivePolyVecAddHom_apply (χ : ι → κ[X]) (x : ι → κ) : additivePolyVecAddHom p χ x = evalCharacter p χ x := rfl

lemma evalCharacter_neg_right (χ : ι → κ[X]) (x : ι → κ) : evalCharacter p χ (-x) = -evalCharacter p χ x :=
  map_neg (additivePolyVecAddHom p χ) x

lemma evalCharacter_sub_right (χ : ι → κ[X]) (x y : ι → κ) : evalCharacter p χ (x - y) = evalCharacter p χ x - evalCharacter p χ y :=
  map_sub (additivePolyVecAddHom p χ) x y

lemma evalCharacter_additivePolyComp (a : κ[X]) (χ : ι → κ[X]) (z : ι → κ) :
    evalCharacter p (fun i => additivePolyComp p a (χ i)) z = evalAdditive p a (evalCharacter p χ z) := by
  simp [evalCharacter, evalAdditive_additivePolyComp, evalAdditive_sum_right]

noncomputable def additivePolyMatrixHom {ι' : Type*} (Φ : ι' → ι → κ[X]) :
    Multiplicative (ι → κ) →* Multiplicative (ι' → κ) :=
  MonoidHom.mk' (fun z => Multiplicative.ofAdd fun l => evalCharacter p (Φ l) z.toAdd) fun _ _ =>
    congrArg Multiplicative.ofAdd (funext fun l => evalCharacter_add_right p (Φ l) _ _)

@[simp] lemma additivePolyMatrixHom_apply {ι' : Type*} (Φ : ι' → ι → κ[X]) (z : Multiplicative (ι → κ)) (l : ι') :
    (additivePolyMatrixHom p Φ z).toAdd l = evalCharacter p (Φ l) z.toAdd := rfl

end

variable {κ : Type*} [Field κ] [IsAlgClosed κ] (p : ℕ) [hp : Fact p.Prime] [CharP κ p]

theorem exists_eval_eq_evalAdditive_of_map_add (Q : κ[X]) (h : ∀ s t, Q.eval (s + t) = Q.eval s + Q.eval t) :
    ∃ a, ∀ t, Q.eval t = evalAdditive p a t := by
  generalize hn : Q.natDegree = n
  induction n using Nat.strong_induction_on generalizing Q with
  | _ n ih =>
  have h0 : Q.eval 0 = 0 := by simpa using h 0 0
  by_cases hd : n = 0
  · refine ⟨0, fun t => ?_⟩
    rw [eq_C_of_natDegree_eq_zero (hn.trans hd)] at h0 ⊢
    simpa using h0
  have h1 : ∀ t, Q.derivative.eval t = Q.coeff 1 := fun t => by
    have : taylor t Q = Q + C (Q.eval t) :=
      Polynomial.funext fun s => by rw [taylor_eval, h]; simp
    rw [← taylor_coeff_one, this, coeff_add, coeff_C]; simp
  have h2 : (Q - C (Q.coeff 1) * X).derivative = 0 :=
    Polynomial.funext fun t => by simp [h1]
  have h3 := expand_contract p h2 hp.out.ne_zero
  set R := contract p (Q - C (Q.coeff 1) * X)
  have h4 : ∀ t, R.eval (t ^ p) = Q.eval t - Q.coeff 1 * t := fun t => by
    rw [← expand_eval, h3]; simp
  have h5 : R.natDegree * p ≤ n := by
    rw [← natDegree_expand, h3]
    refine (natDegree_sub_le _ _).trans (max_le hn.le ((natDegree_C_mul_le _ _).trans ?_))
    rw [natDegree_X]; omega
  obtain ⟨b, hb⟩ := ih R.natDegree (by have := hp.out.two_le; nlinarith [Nat.pos_of_ne_zero hd])
    R (fun s t => by
      obtain ⟨s, rfl⟩ := surjective_frobenius κ p s
      obtain ⟨t, rfl⟩ := surjective_frobenius κ p t
      rw [← map_add]
      simp only [frobenius_def, h4, h]; ring) rfl
  refine ⟨C (Q.coeff 1) + X ^ 1 * b, fun t => ?_⟩
  rw [evalAdditive_add_left, evalAdditive_C, evalAdditive_X_pow_mul, pow_one, ← hb, h4]; ring

theorem exists_eval_eq_evalCharacter_of_map_add {σ : Type*} [Fintype σ] (P : MvPolynomial σ κ)
    (h : ∀ s t, MvPolynomial.eval (s + t) P = MvPolynomial.eval s P + MvPolynomial.eval t P) :
    ∃ χ : σ → κ[X], ∀ z, MvPolynomial.eval z P = evalCharacter p χ z := by
  classical
  have key : ∀ i t, (MvPolynomial.aeval (Pi.single i X : σ → κ[X]) P).eval t =
      MvPolynomial.eval (Pi.single i t) P := fun i t => by
    clear h
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add a b ha hb => simp [ha, hb]
    | mul_X a j ha =>
      by_cases hj : j = i
      · subst hj; simp [ha]
      · simp [hj]
  choose χ hχ using fun i => exists_eval_eq_evalAdditive_of_map_add p
    (MvPolynomial.aeval (Pi.single i X : σ → κ[X]) P) fun s t => by
      rw [key, key, key, Pi.single_add, h]
  refine ⟨χ, fun z => ?_⟩
  have := map_sum (AddMonoidHom.mk' (fun z : σ → κ => MvPolynomial.eval z P) h)
    (fun i => Pi.single i (z i)) Finset.univ
  rw [Finset.univ_sum_single] at this
  exact this.trans (Finset.sum_congr rfl fun i _ => (key i _).symm.trans (hχ i _))

namespace EuclideanComposition
open MvPolynomial
variable {σ : Type*}

noncomputable def translate (c : σ → κ) : MvPolynomial σ κ →ₐ[κ] MvPolynomial σ κ :=
  MvPolynomial.aeval fun i => MvPolynomial.X i + MvPolynomial.C (c i)

lemma eval_translate (c z : σ → κ) (P : MvPolynomial σ κ) :
    MvPolynomial.eval z (translate c P) = MvPolynomial.eval (z + c) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [translate]
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X a j ha => simp only [map_mul, ha]; simp [translate]

lemma totalDegree_translate_prod_X_le (c : σ → κ) (m : Multiset σ) :
    (m.map MvPolynomial.X : Multiset (MvPolynomial σ κ)).prod.totalDegree ≤ m.card ∧
    (translate c (m.map MvPolynomial.X).prod).totalDegree ≤ m.card ∧
    (translate c (m.map MvPolynomial.X).prod - (m.map MvPolynomial.X).prod = 0 ∨
      (translate c (m.map MvPolynomial.X).prod - (m.map MvPolynomial.X).prod).totalDegree < m.card) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons i m ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, map_mul]
    generalize (m.map MvPolynomial.X : Multiset (MvPolynomial σ κ)).prod = Q at *
    have e : translate c (MvPolynomial.X i) = MvPolynomial.X i + MvPolynomial.C (c i) := by simp [translate]
    have hX : ∀ R : MvPolynomial σ κ, (MvPolynomial.X i * R).totalDegree ≤ R.totalDegree + 1 :=
      fun R => (totalDegree_mul _ _).trans (by rw [totalDegree_X]; omega)
    have hC : (MvPolynomial.C (c i) * translate c Q).totalDegree ≤ m.card :=
      (totalDegree_mul _ _).trans (by rw [totalDegree_C]; omega)
    refine ⟨(hX _).trans (by omega), ?_, Or.inr ?_⟩
    · rw [e, add_mul]
      exact (totalDegree_add _ _).trans (max_le ((hX _).trans (by omega)) (by omega))
    · rw [show translate c (MvPolynomial.X i) * translate c Q - MvPolynomial.X i * Q =
        MvPolynomial.X i * (translate c Q - Q) + MvPolynomial.C (c i) * translate c Q by rw [e]; ring]
      refine (totalDegree_add _ _).trans_lt (max_lt ?_ (by omega))
      rcases h3 with h3 | h3
      · simp [h3]
      · exact (hX _).trans_lt (by omega)

lemma totalDegree_translate_sub_le (c : σ → κ) (P : MvPolynomial σ κ) {d : ℕ} (h : P.totalDegree ≤ d + 1) :
    (translate c P - P).totalDegree ≤ d := by
  classical
  have e : translate c P - P = ∑ s ∈ P.support, P.coeff s •
      (translate c (s.toMultiset.map MvPolynomial.X).prod - (s.toMultiset.map MvPolynomial.X).prod) := by
    conv_lhs => rw [P.as_sum, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    have : (s.toMultiset.map MvPolynomial.X).prod = MvPolynomial.monomial s (1 : κ) := by
      rw [MvPolynomial.monomial_eq, Finsupp.toMultiset_map, Finsupp.prod_toMultiset,
        Finsupp.prod_mapDomain_index (by simp) (by intros; rw [pow_add])]
      simp
    rw [this, smul_sub, ← map_smul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [e]
  refine totalDegree_finsetSum_le fun s hs => (totalDegree_smul_le _ _).trans ?_
  have h1 : s.toMultiset.card ≤ d + 1 := by
    rw [Finsupp.card_toMultiset]; exact (le_totalDegree hs).trans h
  rcases (totalDegree_translate_prod_X_le c s.toMultiset).2.2 with h3 | h3
  · simp [h3]
  · omega

theorem exists_evalCharacter_eq_zero_of_eventually_eval_eq_zero [Fintype σ] {A : Type*} [AddGroup A] (φ : A →+ (σ → κ)) (F : Filter A) [F.NeBot]
    (hF : ∀ c, Filter.Tendsto (· + c) F F) {P₀ : MvPolynomial σ κ} (h0 : P₀ ≠ 0)
    (hP₀ : ∀ᶠ x in F, MvPolynomial.eval (φ x) P₀ = 0) :
    ∃ χ : σ → κ[X], χ ≠ 0 ∧ ∀ a, evalCharacter p χ (φ a) = 0 := by
  obtain ⟨P, ⟨P0, hP⟩, hmin⟩ := (InvImage.wf (totalDegree (R := κ) (σ := σ)) wellFounded_lt).has_min
    {P | P ≠ 0 ∧ ∀ᶠ x in F, MvPolynomial.eval (φ x) P = 0} ⟨P₀, h0, hP₀⟩
  obtain ⟨x, hx⟩ := hP.exists
  obtain ⟨d, hd⟩ : ∃ d, P.totalDegree = d + 1 := Nat.exists_eq_succ_of_ne_zero fun h => by
    rw [totalDegree_eq_zero_iff_eq_C.1 h] at hx P0
    rw [MvPolynomial.eval_C] at hx
    exact P0 (by rw [hx, map_zero])
  have hz : ∀ Q : MvPolynomial σ κ, Q.totalDegree ≤ d →
      (∀ᶠ x in F, MvPolynomial.eval (φ x) Q = 0) → Q = 0 := fun Q h1 h2 => by
    by_contra h
    exact hmin Q ⟨h, h2⟩ (show Q.totalDegree < P.totalDegree by omega)
  have h1 : ∀ c z, MvPolynomial.eval (z + φ c) P = MvPolynomial.eval z P := fun c z => by
    have := hz _ (totalDegree_translate_sub_le (φ c) P hd.le) (by
      filter_upwards [hP, (hF c).eventually hP] with y h h'
      rw [map_sub, eval_translate, ← map_add, h, h', sub_zero])
    rw [← eval_translate, sub_eq_zero.1 this]
  have h2 : ∀ c, MvPolynomial.eval (φ c) P = 0 := fun c => by
    have a := h1 c 0
    have b := h1 x 0
    rw [zero_add] at a b
    rw [a, ← b, hx]
  have h3 : ∀ s t, MvPolynomial.eval (s + t) P = MvPolynomial.eval s P + MvPolynomial.eval t P := by
    intro s t
    have := hz (translate t P - P - MvPolynomial.C (MvPolynomial.eval t P))
      ((totalDegree_sub _ _).trans (max_le (totalDegree_translate_sub_le t P hd.le) (by simp)))
      (Filter.Eventually.of_forall fun y => by
        rw [map_sub, map_sub, eval_translate, add_comm, h1, h2, MvPolynomial.eval_C]; ring)
    have := congrArg (MvPolynomial.eval s) this
    rw [map_sub, map_sub, eval_translate, MvPolynomial.eval_C, map_zero] at this
    linear_combination this
  obtain ⟨χ, hχ⟩ := exists_eval_eq_evalCharacter_of_map_add p P h3
  refine ⟨χ, ?_, fun a => (hχ _).symm.trans (h2 a)⟩
  rintro rfl
  exact P0 (MvPolynomial.funext fun z => by rw [hχ]; simp)

end EuclideanComposition

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
