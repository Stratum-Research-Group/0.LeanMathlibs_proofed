import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.BaseChangeChartImage
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.BaseChangeChartRing
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.InteriorShift
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LaurentLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LaurentMonomialEvaluation
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LaurentToricFaceDuality
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialAdjoinNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialFractions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
namespace Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LaurentLocalizationSupplement
open scoped BigOperators
section
universe u

section
variable {k : Type u} [CommRing k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K'] {p : ℕ} {A : Subalgebra k K} {r l : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ}
  {α : Fin r → ℤ} (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p A Q e α) (t : Fin l → K'ˣ) {Q' : AddSubmonoid (Fin (r + l) → ℤ)}

include T in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.unitMonomial_mem {q : Fin r → ℤ} (hq : q ∈ Q) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q ∈ A := by
  have h : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q ∈ Set.range T.σ := ⟨_, T.σmono ⟨q, hq⟩⟩
  rw [T.range] at h
  exact h

include T in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.algebraMap_unitMonomial_mem_laurentLocalization (a : Fin r → ℤ) : algebraMap K K' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e a) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.laurentLocalization A (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e α) t := by
  obtain ⟨M, hM⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.exists_add_nsmul_mem_of_isInterior T.toric T.αint a
  have e1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e a = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e (a + M • α) * (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e α)⁻¹ ^ M := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.unitMonomial_add, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.unitMonomial_nsmul, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.unitMonomial_ne_zero _ _)), mul_one]
  rw [e1, map_mul, map_pow, map_inv₀]
  refine Subalgebra.mul_mem _ ?_ (Subalgebra.pow_mem _ ?_ M)
  · exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.algebraMap_mem_mapToExtensionField (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.unitMonomial_mem T hM)))))
  · exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr rfl)))

include T in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.adjoinMonomials_le_laurentLocalization : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.adjoinMonomials A Q' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.appendUnits e t) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.laurentLocalization A (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e α) t := by
  apply Algebra.adjoin_le
  rintro _ (ha | ⟨q, _, rfl⟩)
  · exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ha)))
  · rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.append_castAdd_natAdd q, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.appendUnits, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.unitMonomial_append]
    exact Subalgebra.mul_mem _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.algebraMap_unitMonomial_mem_laurentLocalization T t _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.unitMonomial_mem_laurentLocalization t _ _)

include T in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.exists_unitMonomial_mul_mem_of_isIntegral (hAn : ∀ x : K, IsIntegral A x → x ∈ A)
    (hAf : ∀ x : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b) (hLN : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.LaurentLocalizationIntegrallyClosed k) (hQ'T : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsToric Q')
    (hα' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsInterior Q' (Fin.append α 0)) (ht : AlgebraicIndependent K (fun i => (t i : K')))
    (hadj : IntermediateField.adjoin K (Set.range fun i => (t i : K')) = ⊤) {x : K'}
    (hx : IsIntegral (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.adjoinMonomials A Q' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.appendUnits e t)) x) :
    ∃ N : ℕ, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.appendUnits e t) (N • Fin.append α 0) * x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.adjoinMonomials A Q' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.appendUnits e t) := by
  have h1 := hLN K K' t ht hadj A hAn hAf (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e α) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.unitMonomial_mem T T.αint.1) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.unitMonomial_ne_zero _ _) x
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.isIntegral_of_le (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.adjoinMonomials_le_laurentLocalization T t) hx)
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.exists_shift_mem_adjoinMonomials_of_mem_laurentLocalization t hQ'T hα' h1
end

end

end Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LaurentLocalizationSupplement
