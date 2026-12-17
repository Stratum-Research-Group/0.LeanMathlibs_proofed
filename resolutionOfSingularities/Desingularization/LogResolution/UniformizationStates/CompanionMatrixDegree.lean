import Desingularization.LogResolution.UniformizationStates.IntegralCoordinateDegreeBound
open Polynomial
open scoped Matrix

namespace Desingularization.LogResolution.AlgClosedValuedFields
namespace ClosureOfAdjoinRange

section
variable {σ K : Type*} [CommRing K]

def IsWeightedDegreeBounded (d k : ℕ) (P : (MvPolynomial σ K)[X]) : Prop :=
  ∀ i, P.coeff i ≠ 0 → i ≤ k ∧ (P.coeff i).totalDegree + d * i ≤ d * k

variable {d k l : ℕ} {P Q : (MvPolynomial σ K)[X]}

theorem IsWeightedDegreeBounded.zero : IsWeightedDegreeBounded d k (0 : (MvPolynomial σ K)[X]) := fun i h => by simp at h

theorem IsWeightedDegreeBounded.add (hP : IsWeightedDegreeBounded d k P) (hQ : IsWeightedDegreeBounded d k Q) : IsWeightedDegreeBounded d k (P + Q) := by
  intro i hi
  rw [coeff_add] at hi ⊢
  by_cases hp : P.coeff i = 0
  · rw [hp, zero_add] at hi ⊢; exact hQ i hi
  by_cases hq : Q.coeff i = 0
  · rw [hq, add_zero] at hi ⊢; exact hP i hp
  obtain ⟨h1, h2⟩ := hP i hp
  obtain ⟨-, h3⟩ := hQ i hq
  refine ⟨h1, ?_⟩
  calc (P.coeff i + Q.coeff i).totalDegree + d * i
      ≤ max (P.coeff i).totalDegree (Q.coeff i).totalDegree + d * i :=
        Nat.add_le_add_right (MvPolynomial.totalDegree_add _ _) _
    _ ≤ d * k := by rw [← max_add_add_right]; exact max_le h2 h3

theorem IsWeightedDegreeBounded.neg (hP : IsWeightedDegreeBounded d k P) : IsWeightedDegreeBounded d k (-P) := by
  intro i hi
  rw [coeff_neg] at hi ⊢
  rw [MvPolynomial.totalDegree_neg]
  exact hP i (neg_ne_zero.1 hi)

theorem IsWeightedDegreeBounded.mul (hP : IsWeightedDegreeBounded d k P) (hQ : IsWeightedDegreeBounded d l Q) : IsWeightedDegreeBounded d (k + l) (P * Q) := by
  intro i hi
  rw [coeff_mul] at hi ⊢
  obtain ⟨⟨a, b⟩, hab, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
  obtain ⟨ha1, -⟩ := hP a (left_ne_zero_of_mul hne)
  obtain ⟨hb1, -⟩ := hQ b (right_ne_zero_of_mul hne)
  have hik : i ≤ k + l := by simp only at hab; omega
  refine ⟨hik, ?_⟩
  have hdi : d * i ≤ d * (k + l) := Nat.mul_le_mul_left _ hik
  have key : (∑ x ∈ Finset.HasAntidiagonal.antidiagonal i, P.coeff x.1 * Q.coeff x.2).totalDegree ≤
      d * (k + l) - d * i := by
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun x hx => ?_)
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases h0 : P.coeff x.1 * Q.coeff x.2 = 0
    · rw [h0, MvPolynomial.totalDegree_zero]; exact Nat.zero_le _
    obtain ⟨-, h1⟩ := hP x.1 (left_ne_zero_of_mul h0)
    obtain ⟨-, h2⟩ := hQ x.2 (right_ne_zero_of_mul h0)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have e1 : d * i = d * x.1 + d * x.2 := by rw [← hx, Nat.mul_add]
    have e2 : d * (k + l) = d * k + d * l := Nat.mul_add _ _ _
    omega
  omega

theorem IsWeightedDegreeBounded.one : IsWeightedDegreeBounded d 0 (1 : (MvPolynomial σ K)[X]) := by
  intro i hi
  rw [coeff_one] at hi ⊢
  split_ifs at hi ⊢ with h
  · subst h; simp
  · exact absurd rfl hi

theorem IsWeightedDegreeBounded.polynomial_X : IsWeightedDegreeBounded d 1 (X : (MvPolynomial σ K)[X]) := by
  intro i hi
  rw [coeff_X] at hi ⊢
  split_ifs at hi ⊢ with h
  · subst h; simp
  · exact absurd rfl hi

theorem IsWeightedDegreeBounded.of_totalDegree_le_const {a : MvPolynomial σ K} (ha : a.totalDegree ≤ d) : IsWeightedDegreeBounded d 1 (C a) := by
  intro i hi
  rw [coeff_C] at hi ⊢
  split_ifs at hi ⊢ with h
  · subst h; simpa using ha
  · exact absurd rfl hi

theorem IsWeightedDegreeBounded.zsmul (u : ℤˣ) (hP : IsWeightedDegreeBounded d k P) : IsWeightedDegreeBounded d k (u • P) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa using hP
  · simpa using hP.neg

theorem IsWeightedDegreeBounded.sum {ι : Type*} (s : Finset ι) (f : ι → (MvPolynomial σ K)[X])
    (h : ∀ i ∈ s, IsWeightedDegreeBounded d k (f i)) : IsWeightedDegreeBounded d k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (IsWeightedDegreeBounded.zero : IsWeightedDegreeBounded d k (0 : (MvPolynomial σ K)[X]))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem IsWeightedDegreeBounded.prod {ι : Type*} (s : Finset ι) (f : ι → (MvPolynomial σ K)[X])
    (h : ∀ i ∈ s, IsWeightedDegreeBounded d 1 (f i)) : IsWeightedDegreeBounded d s.card (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (IsWeightedDegreeBounded.one : IsWeightedDegreeBounded d 0 (1 : (MvPolynomial σ K)[X]))
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_comm]
    exact (h a (Finset.mem_insert_self _ _)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem IsWeightedDegreeBounded.det {n : ℕ} (M : Matrix (Fin n) (Fin n) (MvPolynomial σ K)[X])
    (h : ∀ i j, IsWeightedDegreeBounded d 1 (M i j)) : IsWeightedDegreeBounded d n M.det := by
  rw [Matrix.det_apply]
  refine IsWeightedDegreeBounded.sum _ _ fun τ _ => IsWeightedDegreeBounded.zsmul _ ?_
  have := IsWeightedDegreeBounded.prod (d := d) Finset.univ (fun i => M (τ i) i) fun i _ => h _ _
  simpa using this

theorem totalDegree_charpoly_coeff_le {n : ℕ} (M : Matrix (Fin n) (Fin n) (MvPolynomial σ K))
    (hM : ∀ i j, (M i j).totalDegree ≤ d) (i : ℕ) :
    (M.charpoly.coeff i).totalDegree ≤ (n - i) * d := by
  have hW : IsWeightedDegreeBounded d n M.charpoly := by
    refine IsWeightedDegreeBounded.det _ fun a b => ?_
    rw [Matrix.charmatrix_apply]
    by_cases hab : a = b
    · subst hab
      rw [Matrix.diagonal_apply_eq, sub_eq_add_neg]
      exact IsWeightedDegreeBounded.polynomial_X.add (IsWeightedDegreeBounded.of_totalDegree_le_const (hM a a)).neg
    · rw [Matrix.diagonal_apply_ne _ hab, zero_sub]
      exact (IsWeightedDegreeBounded.of_totalDegree_le_const (hM a b)).neg
  by_cases h0 : M.charpoly.coeff i = 0
  · rw [h0, MvPolynomial.totalDegree_zero]; exact Nat.zero_le _
  obtain ⟨-, h1⟩ := hW i h0
  rw [Nat.sub_mul, Nat.mul_comm n d, Nat.mul_comm i d]
  omega

end

section
variable {R : Type*} [CommRing R]

def companionMatrix (G : R[X]) (n : ℕ) : Matrix (Fin n) (Fin n) R := fun j k =>
  if (j : ℕ) + 1 = k then 1 else if (j : ℕ) + 1 = n then -G.coeff k else 0

theorem totalDegree_companionMatrix_le {σ K : Type*} [CommRing K] (G : (MvPolynomial σ K)[X]) (n c : ℕ)
    (hG : ∀ k, (G.coeff k).totalDegree ≤ c) (j k : Fin n) : ((companionMatrix G n) j k).totalDegree ≤ c := by
  unfold companionMatrix
  split_ifs
  · simp
  · rw [MvPolynomial.totalDegree_neg]; exact hG _
  · simp

theorem totalDegree_pow_le {σ K : Type*} [CommRing K] {n c : ℕ} (M : Matrix (Fin n) (Fin n) (MvPolynomial σ K))
    (hM : ∀ j k, (M j k).totalDegree ≤ c) : ∀ i j k, ((M ^ i) j k).totalDegree ≤ i * c := by
  intro i
  induction i with
  | zero =>
    intro j k
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> simp
  | succ i ih =>
    intro j k
    rw [pow_succ, Matrix.mul_apply]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun l _ => ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have := ih j l
    have := hM l k
    rw [Nat.succ_mul]
    omega

theorem totalDegree_sum_smul_pow_le {σ K : Type*} [CommRing K] {n c m : ℕ} (M : Matrix (Fin n) (Fin n) (MvPolynomial σ K))
    (hM : ∀ j k, (M j k).totalDegree ≤ c) (a : Fin n → MvPolynomial σ K)
    (ha : ∀ i, (a i).totalDegree ≤ m) (j k : Fin n) :
    ((∑ i : Fin n, a i • M ^ (i : ℕ)) j k).totalDegree ≤ m + n * c := by
  rw [Matrix.sum_apply]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
  rw [Matrix.smul_apply, smul_eq_mul]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have h1 := totalDegree_pow_le M hM i j k
  have h2 : (i : ℕ) * c ≤ n * c := Nat.mul_le_mul_right _ i.2.le
  have := ha i
  omega

theorem map_companionMatrix_mulVec_pow_eq_smul {S : Type*} [CommRing S] [Nontrivial S] (φ : R →+* S) {G : R[X]} (hG : G.Monic)
    {n : ℕ} (hn : G.natDegree = n) (t : S) (ht : (G.map φ).eval t = 0) :
    ((companionMatrix G n).map φ) *ᵥ (fun k : Fin n => t ^ (k : ℕ)) = t • (fun k : Fin n => t ^ (k : ℕ)) := by
  funext j
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, companionMatrix, Pi.smul_apply, smul_eq_mul]
  by_cases hj : (j : ℕ) + 1 = n
  · have h1 : ∀ k : Fin n, ¬ ((j : ℕ) + 1 = k) := fun k h => by have := k.2; omega
    have he : ∀ k : Fin n, φ (if (j : ℕ) + 1 = k then 1 else if (j : ℕ) + 1 = n then -G.coeff k else 0)
        * t ^ (k : ℕ) = φ (-G.coeff k) * t ^ (k : ℕ) := fun k => by rw [if_neg (h1 k), if_pos hj]
    rw [Finset.sum_congr rfl fun k _ => he k]
    have hev : (G.map φ).eval t = t ^ n + ∑ k ∈ Finset.range n, φ (G.coeff k) * t ^ k := by
      rw [eval_eq_sum_range, hG.natDegree_map φ, hn, Finset.sum_range_succ, add_comm]
      simp only [coeff_map]
      rw [← hn, hG.coeff_natDegree, map_one, one_mul]
    rw [ht] at hev
    have hs : ∑ k : Fin n, φ (-G.coeff k) * t ^ (k : ℕ) =
        - ∑ k ∈ Finset.range n, φ (G.coeff k) * t ^ k := by
      rw [Fin.sum_univ_eq_sum_range (fun k => φ (-G.coeff k) * t ^ k) n]
      simp [Finset.sum_neg_distrib]
    rw [hs, ← pow_succ', hj]
    linear_combination hev
  · have hlt : (j : ℕ) + 1 < n := lt_of_le_of_ne j.2 hj
    rw [Finset.sum_eq_single (⟨(j : ℕ) + 1, hlt⟩ : Fin n)]
    · simp [pow_succ']
    · intro k _ hk
      have : ¬ ((j : ℕ) + 1 = k) := fun h => hk (Fin.ext h.symm)
      simp [this, hj]
    · simp

theorem pow_mulVec_eq_smul {S : Type*} [CommRing S] {n : ℕ} (T : Matrix (Fin n) (Fin n) S) (γ : Fin n → S) (t : S)
    (h : T *ᵥ γ = t • γ) : ∀ i : ℕ, (T ^ i) *ᵥ γ = t ^ i • γ := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, smul_smul, pow_succ, mul_comm]

theorem sum_mulVec {S : Type*} [CommRing S] {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin n) (Fin n) S) (γ : Fin n → S) :
    (∑ i ∈ s, f i) *ᵥ γ = ∑ i ∈ s, f i *ᵥ γ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.add_mulVec, ih]

theorem aeval_mulVec_eq_smul {F : Type*} [Field F] [Algebra R F] {n : ℕ} (T : Matrix (Fin n) (Fin n) F)
    (γ : Fin n → F) (x : F) (h : T *ᵥ γ = x • γ) (p : R[X]) :
    aeval T p *ᵥ γ = aeval x p • γ := by
  refine Polynomial.induction_on p (fun a => ?_) (fun p q hp hq => ?_) (fun k a ih => ?_)
  · rw [aeval_C, aeval_C, Matrix.algebraMap_eq_diagonal]
    funext j
    simp [Matrix.mulVec_diagonal]
  · rw [map_add, map_add, Matrix.add_mulVec, hp, hq, add_smul]
  · have e1 : aeval T (C a * X ^ (k + 1)) = aeval T (C a * X ^ k) * T := by
      rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    have e2 : aeval x (C a * X ^ (k + 1)) = aeval x (C a * X ^ k) * x := by
      rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    rw [e1, e2, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, smul_smul, mul_comm]

theorem aeval_eq_zero_of_charpoly_eval_eq_zero {F : Type*} [Field F] [Algebra R F] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) (q : R[X]) (hq : aeval A q = 0) (l : F)
    (hl : A.charpoly.eval l = 0) : aeval l q = 0 := by
  rw [Matrix.eval_charpoly] at hl
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hl
  have hAv : A *ᵥ v = l • v := by
    rw [Matrix.sub_mulVec, sub_eq_zero] at hv
    rw [← hv]
    funext j
    simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
  have := aeval_mulVec_eq_smul A v l hAv q
  rw [hq, Matrix.zero_mulVec] at this
  rcases smul_eq_zero.1 this.symm with h | h
  · exact h
  · exact absurd h hv0

end

end ClosureOfAdjoinRange
end Desingularization.LogResolution.AlgClosedValuedFields
