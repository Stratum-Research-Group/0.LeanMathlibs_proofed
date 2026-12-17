import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.LaurentSubalgebraPresentation
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

attribute [local instance] MvPolynomial.algebraMvPolynomial in
theorem exists_evalToField_eq_of_isIntegral (A : Subalgebra k K) {l : ℕ} (v : Fin l → K') (hv : AlgebraicIndependent K v)
    (hgen : IntermediateField.adjoin K (Set.range v) = ⊤) (hA : ∀ x : K, IsIntegral A x → x ∈ A) (y : K') :
    (letI := (evalToField A v).toAlgebra; IsIntegral (MvPolynomial (Fin l) A) y) →
      ∃ f : MvPolynomial (Fin l) A, evalToField A v f = y := by
  letI := (evalToField A v).toAlgebra
  intro hy
  letI : Algebra (MvPolynomial (Fin l) K) K' := (MvPolynomial.aeval (R := K) v).toRingHom.toAlgebra
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin l) K) K') :=
    algebraicIndependent_iff_injective_aeval.mp hv
  haveI : FaithfulSMul (MvPolynomial (Fin l) K) K' := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  haveI : IsFractionRing (MvPolynomial (Fin l) K) K' := by
    apply IsFractionRing.of_field
    intro z
    have hz : z ∈ IntermediateField.adjoin K (Set.range v) := by rw [hgen]; trivial
    obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
    rw [Algebra.adjoin_range_eq_range_aeval] at hr hs
    obtain ⟨f, rfl⟩ := hr
    obtain ⟨g, rfl⟩ := hs
    exact ⟨f, g, rfl⟩
  haveI : IsScalarTower (MvPolynomial (Fin l) A) (MvPolynomial (Fin l) K) K' :=
    IsScalarTower.of_algebraMap_eq (fun f => by
      change evalToField A v f = _
      rw [evalToField_eq_aeval_comp_map]; rfl)
  have hy' : IsIntegral (MvPolynomial (Fin l) K) y := hy.tower_top
  obtain ⟨g, hg⟩ := IsIntegrallyClosed.isIntegral_iff.mp hy'
  have hg' : IsIntegral (MvPolynomial (Fin l) A) g := by
    rw [← isIntegral_algHom_iff (IsScalarTower.toAlgHom (MvPolynomial (Fin l) A) (MvPolynomial (Fin l) K) K')
      hinj]
    rw [IsScalarTower.coe_toAlgHom', hg]; exact hy
  have hc := MvPolynomial.isIntegral_iff_isIntegral_coeff.mp hg'
  have hmem : g ∈ Set.range (MvPolynomial.map (A.val.toRingHom)) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hcg
    obtain ⟨n, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hcg
    exact ⟨⟨_, hA _ (hc n)⟩, rfl⟩
  obtain ⟨f, rfl⟩ := hmem
  exact ⟨f, by rw [evalToField_eq_aeval_comp_map]; exact hg⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation
