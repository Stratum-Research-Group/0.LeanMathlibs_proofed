import Desingularization.HahnEmbedding.AdditiveCover

open Set Polynomial

namespace Desingularization.AbsorbingWords

variable {κ : Type*} [Field κ] (p : ℕ)

@[simp] lemma additivePolyEval_zero_left (x : κ) : additivePolyEval p 0 x = 0 := by simp [additivePolyEval]

lemma additivePolyEval_add_left (a b : κ[X]) (x : κ) : additivePolyEval p (a + b) x = additivePolyEval p a x + additivePolyEval p b x := by
  unfold additivePolyEval
  exact sum_add_index a b _ (by simp) (by intros; ring)

@[simp] lemma additivePolyEval_monomial (i : ℕ) (c x : κ) : additivePolyEval p (monomial i c) x = c * x ^ p ^ i := by
  unfold additivePolyEval
  exact sum_monomial_index _ _ (by simp)

@[simp] lemma additivePolyEval_C (c x : κ) : additivePolyEval p (C c) x = c * x := by
  rw [← monomial_zero_left, additivePolyEval_monomial]; simp

@[simp] lemma additivePolyEval_one (x : κ) : additivePolyEval p 1 x = x := by rw [← C_1, additivePolyEval_C, one_mul]

lemma additivePolyEval_smul_left (c : κ) (a : κ[X]) (x : κ) : additivePolyEval p (c • a) x = c * additivePolyEval p a x := by
  induction a using Polynomial.induction_on' with
  | add a b ha hb => rw [smul_add, additivePolyEval_add_left, additivePolyEval_add_left, ha, hb, mul_add]
  | monomial i d => rw [smul_monomial, additivePolyEval_monomial, additivePolyEval_monomial, smul_eq_mul, mul_assoc]

noncomputable def additivePolyEvalLinear (x : κ) : κ[X] →ₗ[κ] κ where
  toFun a := additivePolyEval p a x
  map_add' a b := additivePolyEval_add_left p a b x
  map_smul' c a := additivePolyEval_smul_left p c a x

lemma additivePolyEval_neg_left (a : κ[X]) (x : κ) : additivePolyEval p (-a) x = -additivePolyEval p a x := map_neg (additivePolyEvalLinear p x) a

lemma additivePolyEval_sub_left (a b : κ[X]) (x : κ) : additivePolyEval p (a - b) x = additivePolyEval p a x - additivePolyEval p b x :=
  map_sub (additivePolyEvalLinear p x) a b

lemma additivePolyEval_sum_left {ι : Type*} (s : Finset ι) (a : ι → κ[X]) (x : κ) :
    additivePolyEval p (∑ i ∈ s, a i) x = ∑ i ∈ s, additivePolyEval p (a i) x := map_sum (additivePolyEvalLinear p x) a s

lemma additivePolyEval_C_mul (c : κ) (a : κ[X]) (x : κ) : additivePolyEval p (C c * a) x = c * additivePolyEval p a x := by
  rw [← smul_eq_C_mul, additivePolyEval_smul_left]

lemma additivePolyEval_X_pow_mul (k : ℕ) (a : κ[X]) (x : κ) : additivePolyEval p (X ^ k * a) x = additivePolyEval p a (x ^ p ^ k) := by
  induction a using Polynomial.induction_on' with
  | add a b ha hb => rw [mul_add, additivePolyEval_add_left, additivePolyEval_add_left, ha, hb]
  | monomial i d => rw [X_pow_mul_monomial, additivePolyEval_monomial, additivePolyEval_monomial, ← pow_mul, ← pow_add,
      add_comm]

lemma additivePolyEval_map {κ' : Type*} [Field κ'] (f : κ →+* κ') (a : κ[X]) (x : κ) :
    additivePolyEval p (a.map f) (f x) = f (additivePolyEval p a x) := by
  induction a using Polynomial.induction_on' with
  | add a b ha hb => rw [Polynomial.map_add, additivePolyEval_add_left, additivePolyEval_add_left, ha, hb, map_add]
  | monomial i d => simp

noncomputable def additivePolyToPoly (a : κ[X]) : κ[X] := a.sum fun i c => monomial (p ^ i) c

lemma eval_additivePolyToPoly (a : κ[X]) (x : κ) : (additivePolyToPoly p a).eval x = additivePolyEval p a x := by
  simp [additivePolyToPoly, additivePolyEval, Polynomial.sum, eval_finsetSum]

variable [hp : Fact p.Prime]

lemma coeff_additivePolyToPoly_pow (a : κ[X]) (i : ℕ) : (additivePolyToPoly p a).coeff (p ^ i) = a.coeff i := by
  have hi := Nat.pow_right_injective hp.out.two_le
  simp only [additivePolyToPoly, Polynomial.sum, finsetSum_coeff, coeff_monomial_apply, hi.eq_iff]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (notMem_support_iff.1 h).symm

lemma natDegree_additivePolyToPoly {a : κ[X]} (ha : a ≠ 0) : (additivePolyToPoly p a).natDegree = p ^ a.natDegree := by
  refine le_antisymm ?_ (le_natDegree_of_ne_zero ?_)
  · refine natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_monomial_le _).trans ?_
    exact Nat.pow_le_pow_right hp.out.pos (le_natDegree_of_mem_supp i hi)
  · rw [coeff_additivePolyToPoly_pow]; exact leadingCoeff_ne_zero.2 ha

lemma leadingCoeff_additivePolyToPoly (a : κ[X]) : (additivePolyToPoly p a).leadingCoeff = a.leadingCoeff := by
  by_cases ha : a = 0
  · simp [ha, additivePolyToPoly]
  · rw [leadingCoeff, natDegree_additivePolyToPoly p ha, coeff_additivePolyToPoly_pow, leadingCoeff]

lemma additivePolyEval_zero_right (a : κ[X]) : additivePolyEval p a 0 = 0 := by
  simp [additivePolyEval, Polynomial.sum, hp.out.ne_zero]

lemma finite_setOf_additivePolyEval_eq {a : κ[X]} (ha : a ≠ 0) (y : κ) : {x | additivePolyEval p a x = y}.Finite := by
  have h : additivePolyToPoly p a - C y ≠ 0 := fun h => by
    have := congrArg natDegree h
    rw [natDegree_sub_C, natDegree_additivePolyToPoly p ha, natDegree_zero] at this
    exact pow_ne_zero _ hp.out.ne_zero this
  refine (finite_setOfPred_isRoot h).subset fun x hx => ?_
  simpa [eval_additivePolyToPoly, sub_eq_zero] using hx

lemma finite_setOf_additivePolyEval_eq_zero {a : κ[X]} (ha : a ≠ 0) : {x | additivePolyEval p a x = 0}.Finite := finite_setOf_additivePolyEval_eq p ha 0

lemma eq_zero_of_forall_additivePolyEval_eq_zero [Infinite κ] {a : κ[X]} (h : ∀ x, additivePolyEval p a x = 0) : a = 0 := by
  by_contra ha
  exact infinite_univ ((finite_setOf_additivePolyEval_eq_zero p ha).subset fun x _ => h x)

lemma additivePolyEval_ext [Infinite κ] {a b : κ[X]} (h : ∀ x, additivePolyEval p a x = additivePolyEval p b x) : a = b :=
  sub_eq_zero.1 (eq_zero_of_forall_additivePolyEval_eq_zero p fun x => by rw [additivePolyEval_sub_left, h, sub_self])

lemma additivePolyEval_surjective [IsAlgClosed κ] {a : κ[X]} (ha : a ≠ 0) : Function.Surjective (additivePolyEval p a) := by
  intro y
  have h : (additivePolyToPoly p a - C y).degree ≠ 0 := fun h => by
    have := natDegree_eq_of_degree_eq_some h
    rw [natDegree_sub_C, natDegree_additivePolyToPoly p ha] at this
    exact pow_ne_zero _ hp.out.ne_zero this
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ h
  exact ⟨x, by simpa [eval_additivePolyToPoly, sub_eq_zero] using hx⟩

variable [CharP κ p]

lemma additivePolyEval_add_right (a : κ[X]) (x y : κ) : additivePolyEval p a (x + y) = additivePolyEval p a x + additivePolyEval p a y := by
  simp [additivePolyEval, Polynomial.sum, add_pow_char_pow, mul_add, Finset.sum_add_distrib]

noncomputable def additivePolyAddHom (a : κ[X]) : κ →+ κ := AddMonoidHom.mk' (additivePolyEval p a) (additivePolyEval_add_right p a)

@[simp] lemma additivePolyAddHom_apply (a : κ[X]) (x : κ) : additivePolyAddHom p a x = additivePolyEval p a x := rfl

lemma additivePolyEval_neg_right (a : κ[X]) (x : κ) : additivePolyEval p a (-x) = -additivePolyEval p a x := map_neg (additivePolyAddHom p a) x

lemma additivePolyEval_sub_right (a : κ[X]) (x y : κ) : additivePolyEval p a (x - y) = additivePolyEval p a x - additivePolyEval p a y :=
  map_sub (additivePolyAddHom p a) x y

lemma additivePolyEval_sum_right {ι : Type*} (s : Finset ι) (a : κ[X]) (x : ι → κ) :
    additivePolyEval p a (∑ i ∈ s, x i) = ∑ i ∈ s, additivePolyEval p a (x i) := map_sum (additivePolyAddHom p a) x s

noncomputable def additiveComp (a b : κ[X]) : κ[X] :=
  a.sum fun i c => C c * X ^ i * b.map (iterateFrobenius κ p i)

lemma additivePolyEval_additiveComp (a b : κ[X]) (x : κ) : additivePolyEval p (additiveComp p a b) x = additivePolyEval p a (additivePolyEval p b x) := by
  rw [additiveComp, Polynomial.sum, additivePolyEval_sum_left, additivePolyEval, Polynomial.sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc, additivePolyEval_C_mul, additivePolyEval_X_pow_mul, ← iterateFrobenius_def, additivePolyEval_map, iterateFrobenius_def]

variable [Infinite κ]

lemma additiveComp_assoc (a b c : κ[X]) : additiveComp p (additiveComp p a b) c = additiveComp p a (additiveComp p b c) :=
  additivePolyEval_ext p fun x => by simp only [additivePolyEval_additiveComp]

lemma additiveComp_add_left (a b c : κ[X]) : additiveComp p (a + b) c = additiveComp p a c + additiveComp p b c :=
  additivePolyEval_ext p fun x => by simp only [additivePolyEval_additiveComp, additivePolyEval_add_left]

lemma additiveComp_add_right (a b c : κ[X]) : additiveComp p a (b + c) = additiveComp p a b + additiveComp p a c :=
  additivePolyEval_ext p fun x => by simp only [additivePolyEval_additiveComp, additivePolyEval_add_left, additivePolyEval_add_right]

@[simp] lemma additiveComp_one_left (a : κ[X]) : additiveComp p 1 a = a := additivePolyEval_ext p fun x => by simp [additivePolyEval_additiveComp]

@[simp] lemma additiveComp_one_right (a : κ[X]) : additiveComp p a 1 = a := additivePolyEval_ext p fun x => by simp [additivePolyEval_additiveComp]

@[simp] lemma additiveComp_zero_left (a : κ[X]) : additiveComp p 0 a = 0 := additivePolyEval_ext p fun x => by simp [additivePolyEval_additiveComp]

@[simp] lemma additiveComp_zero_right (a : κ[X]) : additiveComp p a 0 = 0 :=
  additivePolyEval_ext p fun x => by simp [additivePolyEval_additiveComp, additivePolyEval_zero_right]

lemma additivePolyToPoly_additiveComp (a b : κ[X]) : additivePolyToPoly p (additiveComp p a b) = (additivePolyToPoly p a).comp (additivePolyToPoly p b) :=
  Polynomial.funext fun x => by simp only [eval_comp, eval_additivePolyToPoly, additivePolyEval_additiveComp]

lemma leadingCoeff_additiveComp (a b : κ[X]) :
    (additiveComp p a b).leadingCoeff = a.leadingCoeff * b.leadingCoeff ^ p ^ a.natDegree := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb, hp.out.ne_zero]
  rw [← leadingCoeff_additivePolyToPoly p, additivePolyToPoly_additiveComp, leadingCoeff_comp, leadingCoeff_additivePolyToPoly,
    leadingCoeff_additivePolyToPoly, natDegree_additivePolyToPoly p ha]
  rw [natDegree_additivePolyToPoly p hb]
  exact pow_ne_zero _ hp.out.ne_zero

lemma additiveComp_ne_zero {a b : κ[X]} (ha : a ≠ 0) (hb : b ≠ 0) : additiveComp p a b ≠ 0 := by
  rw [← leadingCoeff_ne_zero, leadingCoeff_additiveComp] at *
  exact mul_ne_zero ha (pow_ne_zero _ hb)

lemma natDegree_additiveComp {a b : κ[X]} (ha : a ≠ 0) (hb : b ≠ 0) :
    (additiveComp p a b).natDegree = a.natDegree + b.natDegree := by
  apply Nat.pow_right_injective hp.out.two_le
  have := congrArg natDegree (additivePolyToPoly_additiveComp p a b)
  rwa [natDegree_comp, natDegree_additivePolyToPoly p ha, natDegree_additivePolyToPoly p hb,
    natDegree_additivePolyToPoly p (additiveComp_ne_zero p ha hb), ← pow_add] at this

lemma natDegree_additiveComp_le (a b : κ[X]) : (additiveComp p a b).natDegree ≤ a.natDegree + b.natDegree := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  exact (natDegree_additiveComp p ha hb).le

end Desingularization.AbsorbingWords
