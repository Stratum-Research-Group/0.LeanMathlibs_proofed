import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentEvaluation
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentMonomialValues
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Polynomial
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {F₀ : EquivariantBoundaryVariety k K 0} {l : ℕ} (X' : FrameOverBase F₀ l K')

theorem isIntegral_of_isIntegral_mul_monomialValue (L : Subalgebra k K) {g : K} {d : Fin l → ℤ}
    (h : IsIntegral (laurentValues X' L) (algebraMap K K' g * monomialValue X' d)) : IsIntegral L g := by
  classical
  obtain ⟨p, hmon, hp⟩ := h
  set m := p.natDegree
  have hex : ∀ j, ∃ f : AddMonoidAlgebra K (Fin l → ℤ), (∀ e, f.coeff e ∈ L) ∧ laurentEval X' f = p.coeff j :=
    fun j => (p.coeff j).2
  choose f hf hfv using hex
  set F : AddMonoidAlgebra K (Fin l → ℤ) :=
    ∑ j ∈ Finset.range (m + 1), f j * AddMonoidAlgebra.single (j • d) (g ^ j) with hFdef
  have hF : F = 0 := by
    apply eq_zero_of_laurentEval_eq_zero X'
    rw [hFdef, map_sum]
    rw [eval₂_eq_sum_range] at hp
    rw [← hp]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, laurentEval_single, hfv, monomialValue_nsmul, map_pow, mul_pow]
    rfl
  have hfm : f m = 1 := by
    apply laurentEval_injective X'
    rw [hfv, map_one]
    have := hmon.coeff_natDegree
    rw [this]; rfl
  have hc : ∀ j, (f j * AddMonoidAlgebra.single (j • d) (g ^ j)).coeff (m • d) =
      (f j).coeff (m • d - j • d) * g ^ j := fun j => AddMonoidAlgebra.coeff_mul_single_apply _ _ _ _
  have h0 : F.coeff (m • d) = 0 := by rw [hF]; rfl
  rw [hFdef, AddMonoidAlgebra.coeff_sum, Finset.sum_apply', Finset.sum_range_succ, hc, hfm, sub_self,
    AddMonoidAlgebra.coeff_one_zero, one_mul] at h0
  set a : Fin m → L := fun i => ⟨(f i).coeff (m • d - (i : ℕ) • d), hf _ _⟩
  refine ⟨X ^ m + ∑ i : Fin m, C (a i) * X ^ (i : ℕ), monic_X_pow_add (degree_sum_fin_lt _), ?_⟩
  rw [← aeval_def, map_add, map_pow, aeval_X, map_sum]
  have e2 : ∑ i : Fin m, aeval g (C (a i) * X ^ (i : ℕ)) =
      ∑ j ∈ Finset.range m, (f j).coeff (m • d - j • d) * g ^ j := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => (f j).coeff (m • d - j • d) * g ^ j) m]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, aeval_C, map_pow, aeval_X]; rfl
  rw [e2, add_comm]
  rw [Finset.sum_congr rfl (fun j _ => hc j)] at h0
  exact h0

end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentMonomialValues
