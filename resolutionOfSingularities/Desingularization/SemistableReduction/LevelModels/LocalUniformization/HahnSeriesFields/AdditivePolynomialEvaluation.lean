import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.AdditiveCoverExistence

open Set Polynomial

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords

variable {κ : Type*} [Field κ] (p : ℕ)

@[simp] lemma evalAdditive_zero_left (x : κ) : evalAdditive p 0 x = 0 := by simp [evalAdditive]

lemma evalAdditive_add_left (a b : κ[X]) (x : κ) : evalAdditive p (a + b) x = evalAdditive p a x + evalAdditive p b x := by
  unfold evalAdditive
  exact sum_add_index a b _ (by simp) (by intros; ring)

@[simp] lemma evalAdditive_monomial (i : ℕ) (c x : κ) : evalAdditive p (monomial i c) x = c * x ^ p ^ i := by
  unfold evalAdditive
  exact sum_monomial_index _ _ (by simp)

@[simp] lemma evalAdditive_C (c x : κ) : evalAdditive p (C c) x = c * x := by
  rw [← monomial_zero_left, evalAdditive_monomial]; simp

@[simp] lemma evalAdditive_one (x : κ) : evalAdditive p 1 x = x := by rw [← C_1, evalAdditive_C, one_mul]

lemma evalAdditive_smul_left (c : κ) (a : κ[X]) (x : κ) : evalAdditive p (c • a) x = c * evalAdditive p a x := by
  induction a using Polynomial.induction_on' with
  | add a b ha hb => rw [smul_add, evalAdditive_add_left, evalAdditive_add_left, ha, hb, mul_add]
  | monomial i d => rw [smul_monomial, evalAdditive_monomial, evalAdditive_monomial, smul_eq_mul, mul_assoc]

noncomputable def additivePolyEvalLinear (x : κ) : κ[X] →ₗ[κ] κ where
  toFun a := evalAdditive p a x
  map_add' a b := evalAdditive_add_left p a b x
  map_smul' c a := evalAdditive_smul_left p c a x

lemma evalAdditive_neg_left (a : κ[X]) (x : κ) : evalAdditive p (-a) x = -evalAdditive p a x := map_neg (additivePolyEvalLinear p x) a

lemma evalAdditive_sub_left (a b : κ[X]) (x : κ) : evalAdditive p (a - b) x = evalAdditive p a x - evalAdditive p b x :=
  map_sub (additivePolyEvalLinear p x) a b

lemma evalAdditive_sum_left {ι : Type*} (s : Finset ι) (a : ι → κ[X]) (x : κ) :
    evalAdditive p (∑ i ∈ s, a i) x = ∑ i ∈ s, evalAdditive p (a i) x := map_sum (additivePolyEvalLinear p x) a s

lemma evalAdditive_C_mul (c : κ) (a : κ[X]) (x : κ) : evalAdditive p (C c * a) x = c * evalAdditive p a x := by
  rw [← smul_eq_C_mul, evalAdditive_smul_left]

lemma evalAdditive_X_pow_mul (k : ℕ) (a : κ[X]) (x : κ) : evalAdditive p (X ^ k * a) x = evalAdditive p a (x ^ p ^ k) := by
  induction a using Polynomial.induction_on' with
  | add a b ha hb => rw [mul_add, evalAdditive_add_left, evalAdditive_add_left, ha, hb]
  | monomial i d => rw [X_pow_mul_monomial, evalAdditive_monomial, evalAdditive_monomial, ← pow_mul, ← pow_add,
      add_comm]

lemma evalAdditive_map {κ' : Type*} [Field κ'] (f : κ →+* κ') (a : κ[X]) (x : κ) :
    evalAdditive p (a.map f) (f x) = f (evalAdditive p a x) := by
  induction a using Polynomial.induction_on' with
  | add a b ha hb => rw [Polynomial.map_add, evalAdditive_add_left, evalAdditive_add_left, ha, hb, map_add]
  | monomial i d => simp

noncomputable def additivePolyToPolynomial (a : κ[X]) : κ[X] := a.sum fun i c => monomial (p ^ i) c

lemma eval_additivePolyToPolynomial (a : κ[X]) (x : κ) : (additivePolyToPolynomial p a).eval x = evalAdditive p a x := by
  simp [additivePolyToPolynomial, evalAdditive, Polynomial.sum, eval_finsetSum]

variable [hp : Fact p.Prime]

lemma coeff_additivePolyToPolynomial (a : κ[X]) (i : ℕ) : (additivePolyToPolynomial p a).coeff (p ^ i) = a.coeff i := by
  have hi := Nat.pow_right_injective hp.out.two_le
  simp only [additivePolyToPolynomial, Polynomial.sum, finsetSum_coeff, coeff_monomial_apply, hi.eq_iff]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (notMem_support_iff.1 h).symm

lemma natDegree_additivePolyToPolynomial {a : κ[X]} (ha : a ≠ 0) : (additivePolyToPolynomial p a).natDegree = p ^ a.natDegree := by
  refine le_antisymm ?_ (le_natDegree_of_ne_zero ?_)
  · refine natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_monomial_le _).trans ?_
    exact Nat.pow_le_pow_right hp.out.pos (le_natDegree_of_mem_supp i hi)
  · rw [coeff_additivePolyToPolynomial]; exact leadingCoeff_ne_zero.2 ha

lemma leadingCoeff_additivePolyToPolynomial (a : κ[X]) : (additivePolyToPolynomial p a).leadingCoeff = a.leadingCoeff := by
  by_cases ha : a = 0
  · simp [ha, additivePolyToPolynomial]
  · rw [leadingCoeff, natDegree_additivePolyToPolynomial p ha, coeff_additivePolyToPolynomial, leadingCoeff]

lemma evalAdditive_zero_right (a : κ[X]) : evalAdditive p a 0 = 0 := by
  simp [evalAdditive, Polynomial.sum, hp.out.ne_zero]

lemma finite_evalAdditive_fiber {a : κ[X]} (ha : a ≠ 0) (y : κ) : {x | evalAdditive p a x = y}.Finite := by
  have h : additivePolyToPolynomial p a - C y ≠ 0 := fun h => by
    have := congrArg natDegree h
    rw [natDegree_sub_C, natDegree_additivePolyToPolynomial p ha, natDegree_zero] at this
    exact pow_ne_zero _ hp.out.ne_zero this
  refine (finite_setOfPred_isRoot h).subset fun x hx => ?_
  simpa [eval_additivePolyToPolynomial, sub_eq_zero] using hx

lemma finite_evalAdditive_ker {a : κ[X]} (ha : a ≠ 0) : {x | evalAdditive p a x = 0}.Finite := finite_evalAdditive_fiber p ha 0

lemma eq_zero_of_evalAdditive_eq_zero [Infinite κ] {a : κ[X]} (h : ∀ x, evalAdditive p a x = 0) : a = 0 := by
  by_contra ha
  exact infinite_univ ((finite_evalAdditive_ker p ha).subset fun x _ => h x)

lemma evalAdditive_ext [Infinite κ] {a b : κ[X]} (h : ∀ x, evalAdditive p a x = evalAdditive p b x) : a = b :=
  sub_eq_zero.1 (eq_zero_of_evalAdditive_eq_zero p fun x => by rw [evalAdditive_sub_left, h, sub_self])

lemma evalAdditive_surjective [IsAlgClosed κ] {a : κ[X]} (ha : a ≠ 0) : Function.Surjective (evalAdditive p a) := by
  intro y
  have h : (additivePolyToPolynomial p a - C y).degree ≠ 0 := fun h => by
    have := natDegree_eq_of_degree_eq_some h
    rw [natDegree_sub_C, natDegree_additivePolyToPolynomial p ha] at this
    exact pow_ne_zero _ hp.out.ne_zero this
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ h
  exact ⟨x, by simpa [eval_additivePolyToPolynomial, sub_eq_zero] using hx⟩

variable [CharP κ p]

lemma evalAdditive_add_right (a : κ[X]) (x y : κ) : evalAdditive p a (x + y) = evalAdditive p a x + evalAdditive p a y := by
  simp [evalAdditive, Polynomial.sum, add_pow_char_pow, mul_add, Finset.sum_add_distrib]

noncomputable def additivePolyAddHom (a : κ[X]) : κ →+ κ := AddMonoidHom.mk' (evalAdditive p a) (evalAdditive_add_right p a)

@[simp] lemma additivePolyAddHom_apply (a : κ[X]) (x : κ) : additivePolyAddHom p a x = evalAdditive p a x := rfl

lemma evalAdditive_neg_right (a : κ[X]) (x : κ) : evalAdditive p a (-x) = -evalAdditive p a x := map_neg (additivePolyAddHom p a) x

lemma evalAdditive_sub_right (a : κ[X]) (x y : κ) : evalAdditive p a (x - y) = evalAdditive p a x - evalAdditive p a y :=
  map_sub (additivePolyAddHom p a) x y

lemma evalAdditive_sum_right {ι : Type*} (s : Finset ι) (a : κ[X]) (x : ι → κ) :
    evalAdditive p a (∑ i ∈ s, x i) = ∑ i ∈ s, evalAdditive p a (x i) := map_sum (additivePolyAddHom p a) x s

noncomputable def additivePolyComp (a b : κ[X]) : κ[X] :=
  a.sum fun i c => C c * X ^ i * b.map (iterateFrobenius κ p i)

lemma evalAdditive_additivePolyComp (a b : κ[X]) (x : κ) : evalAdditive p (additivePolyComp p a b) x = evalAdditive p a (evalAdditive p b x) := by
  rw [additivePolyComp, Polynomial.sum, evalAdditive_sum_left, evalAdditive, Polynomial.sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc, evalAdditive_C_mul, evalAdditive_X_pow_mul, ← iterateFrobenius_def, evalAdditive_map, iterateFrobenius_def]

variable [Infinite κ]

lemma additivePolyComp_assoc (a b c : κ[X]) : additivePolyComp p (additivePolyComp p a b) c = additivePolyComp p a (additivePolyComp p b c) :=
  evalAdditive_ext p fun x => by simp only [evalAdditive_additivePolyComp]

lemma additivePolyComp_add_left (a b c : κ[X]) : additivePolyComp p (a + b) c = additivePolyComp p a c + additivePolyComp p b c :=
  evalAdditive_ext p fun x => by simp only [evalAdditive_additivePolyComp, evalAdditive_add_left]

lemma additivePolyComp_add_right (a b c : κ[X]) : additivePolyComp p a (b + c) = additivePolyComp p a b + additivePolyComp p a c :=
  evalAdditive_ext p fun x => by simp only [evalAdditive_additivePolyComp, evalAdditive_add_left, evalAdditive_add_right]

@[simp] lemma additivePolyComp_one_left (a : κ[X]) : additivePolyComp p 1 a = a := evalAdditive_ext p fun x => by simp [evalAdditive_additivePolyComp]

@[simp] lemma additivePolyComp_one_right (a : κ[X]) : additivePolyComp p a 1 = a := evalAdditive_ext p fun x => by simp [evalAdditive_additivePolyComp]

@[simp] lemma additivePolyComp_zero_left (a : κ[X]) : additivePolyComp p 0 a = 0 := evalAdditive_ext p fun x => by simp [evalAdditive_additivePolyComp]

@[simp] lemma additivePolyComp_zero_right (a : κ[X]) : additivePolyComp p a 0 = 0 :=
  evalAdditive_ext p fun x => by simp [evalAdditive_additivePolyComp, evalAdditive_zero_right]

lemma additivePolyToPolynomial_additivePolyComp (a b : κ[X]) : additivePolyToPolynomial p (additivePolyComp p a b) = (additivePolyToPolynomial p a).comp (additivePolyToPolynomial p b) :=
  Polynomial.funext fun x => by simp only [eval_comp, eval_additivePolyToPolynomial, evalAdditive_additivePolyComp]

lemma leadingCoeff_additivePolyComp (a b : κ[X]) :
    (additivePolyComp p a b).leadingCoeff = a.leadingCoeff * b.leadingCoeff ^ p ^ a.natDegree := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb, hp.out.ne_zero]
  rw [← leadingCoeff_additivePolyToPolynomial p, additivePolyToPolynomial_additivePolyComp, leadingCoeff_comp, leadingCoeff_additivePolyToPolynomial,
    leadingCoeff_additivePolyToPolynomial, natDegree_additivePolyToPolynomial p ha]
  rw [natDegree_additivePolyToPolynomial p hb]
  exact pow_ne_zero _ hp.out.ne_zero

lemma additivePolyComp_ne_zero {a b : κ[X]} (ha : a ≠ 0) (hb : b ≠ 0) : additivePolyComp p a b ≠ 0 := by
  rw [← leadingCoeff_ne_zero, leadingCoeff_additivePolyComp] at *
  exact mul_ne_zero ha (pow_ne_zero _ hb)

lemma natDegree_additivePolyComp {a b : κ[X]} (ha : a ≠ 0) (hb : b ≠ 0) :
    (additivePolyComp p a b).natDegree = a.natDegree + b.natDegree := by
  apply Nat.pow_right_injective hp.out.two_le
  have := congrArg natDegree (additivePolyToPolynomial_additivePolyComp p a b)
  rwa [natDegree_comp, natDegree_additivePolyToPolynomial p ha, natDegree_additivePolyToPolynomial p hb,
    natDegree_additivePolyToPolynomial p (additivePolyComp_ne_zero p ha hb), ← pow_add] at this

lemma natDegree_additivePolyComp_le (a b : κ[X]) : (additivePolyComp p a b).natDegree ≤ a.natDegree + b.natDegree := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  exact (natDegree_additivePolyComp p ha hb).le

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
