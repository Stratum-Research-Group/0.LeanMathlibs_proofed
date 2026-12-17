import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.MonomialSpanSeparability.ReductionData
open Polynomial

universe u

namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.PBasisSpanning.PolynomialRelation

variable {C : Type u} [Field C]

noncomputable def chainProperty (p m : ℕ) (a : ℕ → C) : ℕ → C[X]
  | 0 => X
  | (j + 1) => chainProperty p m a j ^ p - Polynomial.C (a (m - j)) * X

lemma monic_relationPolynomial {p : ℕ} (hp : 2 ≤ p) (m : ℕ) (a : ℕ → C) :
    ∀ j, (chainProperty p m a j).Monic ∧ (chainProperty p m a j).natDegree = p ^ j := by
  intro j
  induction j with
  | zero => exact ⟨monic_X, by simp [chainProperty]⟩
  | succ j ih =>
    obtain ⟨hm, hd⟩ := ih
    have hQ : (chainProperty p m a j ^ p).Monic := hm.pow p
    have hQd : (chainProperty p m a j ^ p).natDegree = p ^ (j + 1) := by
      rw [hm.natDegree_pow, hd, pow_succ, mul_comm]
    have h2 : 2 ≤ p ^ (j + 1) := le_trans hp (Nat.le_self_pow (Nat.succ_ne_zero j) p)
    have hR : (Polynomial.C (a (m - j)) * X).natDegree < (chainProperty p m a j ^ p).natDegree := by
      rw [hQd]
      exact lt_of_le_of_lt ((natDegree_C_mul_le _ _).trans natDegree_X_le) (by omega)
    refine ⟨hQ.sub_of_left (degree_lt_degree hR), ?_⟩
    show (chainProperty p m a j ^ p - Polynomial.C (a (m - j)) * X).natDegree = p ^ (j + 1)
    rw [natDegree_sub_eq_left_of_natDegree_lt hR, hQd]

theorem aeval_relationPolynomial_eq_zero [IsAlgClosed C] {p : ℕ} (hp : 2 ≤ p) (m : ℕ) (a : ℕ → C) :
    ∃ y : ℕ → C, (∀ k < m, y k = y (k + 1) ^ p - a (k + 1) * y m) ∧ y 0 ^ p - a 0 * y m = 1 := by
  obtain ⟨hm, hd⟩ := monic_relationPolynomial hp m a m
  set F : C[X] := chainProperty p m a m ^ p - (Polynomial.C (a 0) * X + 1) with hFdef
  have hQd : (chainProperty p m a m ^ p).natDegree = p ^ (m + 1) := by
    rw [hm.natDegree_pow, hd, pow_succ, mul_comm]
  have h2 : 2 ≤ p ^ (m + 1) := le_trans hp (Nat.le_self_pow (Nat.succ_ne_zero m) p)
  have hR : (Polynomial.C (a 0) * X + 1).natDegree < (chainProperty p m a m ^ p).natDegree := by
    rw [hQd]
    refine lt_of_le_of_lt (natDegree_add_le _ _) ?_
    have h1 : (Polynomial.C (a 0) * X).natDegree ≤ 1 :=
      (natDegree_C_mul_le _ _).trans natDegree_X_le
    simp only [natDegree_one]
    omega
  have hFm : F.Monic := (hm.pow p).sub_of_left (degree_lt_degree hR)
  have hFd : F.natDegree = p ^ (m + 1) := by
    rw [hFdef, natDegree_sub_eq_left_of_natDegree_lt hR, hQd]
  have hdeg : F.degree ≠ 0 := by
    rw [degree_eq_natDegree hFm.ne_zero, hFd]
    exact_mod_cast (show p ^ (m + 1) ≠ 0 by omega)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root F hdeg
  refine ⟨fun k => (chainProperty p m a (m - k)).eval z, ?_, ?_⟩
  · intro k hk
    have e1 : m - k = (m - (k + 1)) + 1 := by omega
    have e2 : m - (m - (k + 1)) = k + 1 := by omega
    show eval z (chainProperty p m a (m - k)) =
      eval z (chainProperty p m a (m - (k + 1))) ^ p - a (k + 1) * eval z (chainProperty p m a (m - m))
    rw [e1, show chainProperty p m a (m - (k + 1) + 1) = chainProperty p m a (m - (k + 1)) ^ p -
      Polynomial.C (a (m - (m - (k + 1)))) * X from rfl, e2, Nat.sub_self]
    simp [chainProperty]
  · simp only [Nat.sub_self, Nat.sub_zero]
    have := hz
    rw [IsRoot.def, hFdef, eval_sub, eval_pow, eval_add, eval_mul, eval_C, eval_X,
      eval_one] at this
    simp only [chainProperty, eval_X]
    linear_combination this

variable {V : Type u} [AddCommGroup V] [Module C V]

theorem exists_polynomial_relation [FiniteDimensional C V] (φ : V →+ V) (b : V) :
    ∃ (n : ℕ) (a : ℕ → C), φ^[n] b = ∑ k ∈ Finset.range n, a k • φ^[k] b := by
  classical
  let f : ℕ →o Submodule C V := ⟨fun n => Submodule.span C (Set.range (fun k : Fin n => φ^[k] b)),
    fun n n' h => Submodule.span_mono (by rintro _ ⟨k, rfl⟩; exact ⟨Fin.castLE h k, rfl⟩)⟩
  obtain ⟨n, hn⟩ := (monotone_stabilizes_iff_noetherian.mpr inferInstance) f
  have hmem : φ^[n] b ∈ f n := by
    rw [hn (n + 1) (Nat.le_succ n)]
    exact Submodule.subset_span ⟨Fin.last n, rfl⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun C).mp hmem
  refine ⟨n, fun k => if h : k < n then c ⟨k, h⟩ else 0, ?_⟩
  rw [← hc, ← Fin.sum_univ_eq_sum_range
    (fun k => (if h : k < n then c ⟨k, h⟩ else 0) • φ^[k] b) n]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.PBasisSpanning.PolynomialRelation

namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.PBasisSpanning

open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.PBasisSpanning.PolynomialRelation in
theorem isAlgebraic_of_exists_relation : ExistsChain := by
  intro p C V _ _ _ hp _ _ _ φ hφ b
  have hp2 : 2 ≤ p := hp.two_le
  obtain ⟨n, a, hrel⟩ := exists_polynomial_relation (C := C) φ b
  rcases n with _ | m
  · refine ⟨0, ?_⟩
    simp only [Finset.range_zero, Finset.sum_empty, Function.iterate_zero, id] at hrel
    simp [hrel]
  obtain ⟨y, hy, hy0⟩ := aeval_relationPolynomial_eq_zero (C := C) hp2 m a
  set e : ℕ → V := fun k => φ^[k] b with he
  have hsucc : ∀ k, φ (e k) = e (k + 1) := fun k => by
    simp only [he]; rw [Function.iterate_succ_apply']
  refine ⟨∑ k ∈ Finset.range (m + 1), y k ^ p • e k, ?_⟩
  have hφh : φ (∑ k ∈ Finset.range (m + 1), y k ^ p • e k) =
      ∑ k ∈ Finset.range (m + 1), y k • e (k + 1) := by
    rw [map_sum]; exact Finset.sum_congr rfl fun k _ => by rw [hφ, hsucc]
  have hrel' : e (m + 1) = a 0 • e 0 + ∑ k ∈ Finset.range m, a (k + 1) • e (k + 1) := by
    have := hrel; rw [Finset.sum_range_succ'] at this; exact this.trans (add_comm _ _)
  have hyk : ∀ k ∈ Finset.range m, y (k + 1) ^ p • e (k + 1) =
      y k • e (k + 1) + (y m * a (k + 1)) • e (k + 1) := by
    intro k hk
    rw [hy k (Finset.mem_range.mp hk), ← add_smul]; congr 1; ring
  have hy0' : y 0 ^ p = 1 + y m * a 0 := by linear_combination hy0
  rw [hφh, Finset.sum_range_succ', Finset.sum_range_succ, hrel', Finset.sum_congr rfl hyk, hy0',
    Finset.sum_add_distrib]
  simp only [add_smul, one_smul, mul_smul, smul_add, Finset.smul_sum]
  have hb : e 0 = b := rfl
  rw [hb]
  abel

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.PBasisSpanning
