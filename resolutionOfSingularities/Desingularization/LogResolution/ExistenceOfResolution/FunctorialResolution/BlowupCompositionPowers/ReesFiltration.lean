import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.ReesFiltration
open Polynomial

universe u

section

variable {A : Type u} [CommRing A]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.reesFiltrationIdeal (I : Ideal A) (E : ℕ → Ideal A) (hmul : ∀ i j, I ^ i * E j ≤ E (i + j)) :
    Ideal (reesAlgebra I) where
  carrier := {p | ∀ k, (p : A[X]).coeff k ∈ E k}
  add_mem' {p q} hp hq k := by
    simp only [Set.mem_ofPred_eq, Subalgebra.coe_add, coeff_add] at *
    exact add_mem (hp k) (hq k)
  zero_mem' k := by simp
  smul_mem' q p hp k := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, Subalgebra.coe_mul, coeff_mul] at *
    refine Ideal.sum_mem _ fun x hx => ?_
    have hx' : x.1 + x.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    have hq : (q : A[X]).coeff x.1 ∈ I ^ x.1 := (mem_reesAlgebra_iff I _).1 q.2 x.1
    have := hmul x.1 x.2 (Ideal.mul_mem_mul hq (hp x.2))
    rwa [hx'] at this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.exists_filtration_stable [IsNoetherianRing A] (I : Ideal A) (E : ℕ → Ideal A) (hE : ∀ j, E j ≤ I ^ j)
    (hmul : ∀ i j, I ^ i * E j ≤ E (i + j)) :
    ∃ D, ∀ j ≥ D, E (j + 1) ≤ I * E j := by
  classical
  obtain ⟨T, hT⟩ := (IsNoetherian.noetherian (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.reesFiltrationIdeal I E hmul) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.reesFiltrationIdeal I E hmul).FG)
  refine ⟨T.sup (fun t => (t : A[X]).natDegree), fun j hj e he => ?_⟩
  have hpS : monomial (j + 1) e ∈ reesAlgebra I := by
    rw [mem_reesAlgebra_iff]
    intro i
    rw [Polynomial.coeff_monomial_apply]
    split_ifs with h
    · subst h; exact hE _ he
    · exact zero_mem _
  let p : reesAlgebra I := ⟨monomial (j + 1) e, hpS⟩
  have hp : p ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.reesFiltrationIdeal I E hmul := by
    intro k
    show (monomial (j + 1) e).coeff k ∈ E k
    rw [Polynomial.coeff_monomial_apply]
    split_ifs with h
    · subst h; exact he
    · exact zero_mem _
  rw [← hT] at hp
  obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.1 hp
  have key : e = ((∑ t ∈ T, f t • t : reesAlgebra I) : A[X]).coeff (j + 1) := by
    rw [hf]; show e = (monomial (j + 1) e).coeff (j + 1); simp
  rw [key]
  rw [AddSubmonoidClass.coe_finsetSum, finsetSum_coeff]
  simp only [smul_eq_mul, Subalgebra.coe_mul, coeff_mul]
  refine Ideal.sum_mem _ fun t ht => Ideal.sum_mem _ fun x hx => ?_
  have hx' : x.1 + x.2 = j + 1 := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  by_cases hl : x.2 ≤ j
  · obtain ⟨i, hi⟩ : ∃ i, x.1 = i + 1 := ⟨x.1 - 1, by omega⟩
    have hq : (f t : A[X]).coeff x.1 ∈ I ^ x.1 := (mem_reesAlgebra_iff I _).1 (f t).2 x.1
    have hte : (t : A[X]).coeff x.2 ∈ E x.2 := by
      have h0 : t ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.reesFiltrationIdeal I E hmul := hT ▸ Ideal.subset_span ht
      exact h0 x.2
    rw [hi]
    rw [hi, pow_succ'] at hq
    have h1 := Ideal.mul_mem_mul hq hte
    rw [mul_assoc] at h1
    have h2 := Ideal.mul_mono_right (hmul i x.2) h1
    have hij : i + x.2 = j := by omega
    rwa [hij] at h2
  · have hdeg : (t : A[X]).natDegree < x.2 := by
      have := Finset.le_sup (f := fun t : reesAlgebra I => (t : A[X]).natDegree) ht
      omega
    rw [coeff_eq_zero_of_natDegree_lt hdeg, mul_zero]
    exact zero_mem _

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.ReesFiltration
