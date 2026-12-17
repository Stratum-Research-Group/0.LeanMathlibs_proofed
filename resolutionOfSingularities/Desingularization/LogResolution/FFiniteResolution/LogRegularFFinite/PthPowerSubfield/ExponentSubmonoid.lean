import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.LogChartRing
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.IntegerMonomials
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
open scoped BigOperators

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.LogCoordinates

open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.BirationalAlgebra.LogCharts Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.PowMulMonomialDecomposition

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r c d : ℕ}

def exponentSubmonoid (Q : AddSubmonoid (Fin r → ℤ)) (c d : ℕ) : AddSubmonoid (Fin r ⊕ Fin c ⊕ Fin d → ℤ) where
  carrier := {γ | (fun i => γ (Sum.inl i)) ∈ Q ∧ ∀ j, 0 ≤ γ (Sum.inr j)}
  add_mem' {a b} ha hb := ⟨Q.add_mem ha.1 hb.1, fun j => by simpa using add_nonneg (ha.2 j) (hb.2 j)⟩
  zero_mem' := ⟨Q.zero_mem, fun j => le_refl _⟩

theorem intMonomial_logCoordinates_eq_laurentMonomial_mul_prod (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K) (γ : Fin r ⊕ Fin c ⊕ Fin d → ℤ) :
    intMonomial (logCoordinates e y W) γ = laurentMonomial e (fun i => γ (Sum.inl i)) * ∏ j, (Sum.elim y W j) ^ γ (Sum.inr j) := by
  unfold intMonomial
  rw [Fintype.prod_sum_type]
  congr 1
  simp [laurentMonomial, logCoordinates]

theorem intMonomial_logCoordinates_sumElim_zero (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K) (a : Fin r → ℤ) :
    intMonomial (logCoordinates e y W) (Sum.elim a 0) = laurentMonomial e a := by
  rw [intMonomial_logCoordinates_eq_laurentMonomial_mul_prod]; simp

theorem prod_pow_mem_of_nonneg (R : Subalgebra k K) (y : Fin c → K) (W : Fin d → K) (hy : ∀ j, y j ∈ R) (hW : ∀ j, W j ∈ R)
    (γ : Fin r ⊕ Fin c ⊕ Fin d → ℤ) (hγ : ∀ j, 0 ≤ γ (Sum.inr j)) :
    ∏ j, (Sum.elim y W j) ^ γ (Sum.inr j) ∈ R := by
  refine Subalgebra.prod_mem _ fun j _ => ?_
  rw [← Int.toNat_of_nonneg (hγ j), zpow_natCast]
  refine Subalgebra.pow_mem _ ?_ _
  rcases j with j | j
  exacts [hy j, hW j]

theorem piSingle_inr_comp_inl_mem (Q : AddSubmonoid (Fin r → ℤ)) (j : Fin c ⊕ Fin d) :
    (fun i => (Pi.single (Sum.inr j : Fin r ⊕ Fin c ⊕ Fin d) (1 : ℤ) : Fin r ⊕ Fin c ⊕ Fin d → ℤ) (Sum.inl i)) ∈ Q := by
  have : (fun i => (Pi.single (Sum.inr j : Fin r ⊕ Fin c ⊕ Fin d) (1 : ℤ) : Fin r ⊕ Fin c ⊕ Fin d → ℤ) (Sum.inl i)) = 0 :=
    funext fun i => Pi.single_eq_of_ne (by simp) _
  rw [this]; exact Q.zero_mem

theorem eq_pow_or_eq_intMonomial_of_mem_generators (A : Set K) (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K)
    (p : ℕ) : ∀ x ∈ ({x | ∃ a ∈ A, x = a ^ p} ∪ {f | ∃ a ∈ Q, f = laurentMonomial e a} ∪ Set.range y ∪ Set.range W),
    (∃ a ∈ A, x = a ^ p) ∨ ∃ γ ∈ exponentSubmonoid Q c d, x = intMonomial (logCoordinates e y W) γ := by
  rintro x (((h | ⟨a, ha, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩)
  · exact Or.inl h
  · exact Or.inr ⟨Sum.elim a 0, ⟨by simpa using ha, fun j => by simp⟩, (intMonomial_logCoordinates_sumElim_zero e y W a).symm⟩
  · refine Or.inr ⟨Pi.single (Sum.inr (Sum.inl j)) 1, ⟨piSingle_inr_comp_inl_mem Q _, fun j' => ?_⟩, ?_⟩
    · by_cases h : Sum.inr j' = (Sum.inr (Sum.inl j) : Fin r ⊕ Fin c ⊕ Fin d)
      · rw [h]; simp
      · rw [Pi.single_eq_of_ne h]
    · rw [intMonomial_single]; rfl
  · refine Or.inr ⟨Pi.single (Sum.inr (Sum.inr j)) 1, ⟨piSingle_inr_comp_inl_mem Q _, fun j' => ?_⟩, ?_⟩
    · by_cases h : Sum.inr j' = (Sum.inr (Sum.inr j) : Fin r ⊕ Fin c ⊕ Fin d)
      · rw [h]; simp
      · rw [Pi.single_eq_of_ne h]
    · rw [intMonomial_single]; rfl

theorem ringExpChar_prime_and_charP_of_fFiniteCharPos (k K : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] [Field K] [Algebra k K] :
    (ringExpChar K).Prime ∧ CharP K (ringExpChar K) :=
  Desingularization.LogResolution.ringExpChar_prime_and_charP_of_one_lt K (by rw [Desingularization.LogResolution.ringExpChar_eq_of_algebra k K]; exact Desingularization.LogResolution.FFiniteCharPos.pos)

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.LogCoordinates
