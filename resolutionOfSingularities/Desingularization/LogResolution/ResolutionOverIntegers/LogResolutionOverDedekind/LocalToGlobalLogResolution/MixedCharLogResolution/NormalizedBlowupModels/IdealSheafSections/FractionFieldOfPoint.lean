import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.IdealSheafSections.IntegrallyClosedStalk
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.FunctionFieldModels.NormalizedBlowupModel.NormalizationModel
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

theorem exists_germ_mul_eq_germ {W : S.Opens} (hW : IsAffineOpen W) {x : S} (hx : x ∈ W) (a : S.presheaf.stalk x) :
    ∃ b t : Γ(S, W), IsUnit ((S.presheaf.germ W x hx).hom t) ∧
      a * (S.presheaf.germ W x hx).hom t = (S.presheaf.germ W x hx).hom b := by
  let _ : Algebra Γ(S, W) (S.presheaf.stalk x) := (S.presheaf.germ W x hx).hom.toAlgebra
  have := hW.isLocalization_stalk ⟨x, hx⟩
  obtain ⟨⟨b, t⟩, rfl⟩ := IsLocalization.mk'_surjective (hW.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl a
  refine ⟨b, t, IsLocalization.map_units (S.presheaf.stalk x) t, ?_⟩
  exact IsLocalization.mk'_spec (S.presheaf.stalk x) b t

theorem isFractionField_point (x : S) : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsFractionField (M.point x) := by
  intro y
  obtain ⟨z, rfl⟩ := M.bij.2 y
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := S.presheaf.stalk x) z
  have hb0 : algebraMap (S.presheaf.stalk x) S.functionField b ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have e : ∀ c : S.presheaf.stalk x,
      M.φ (algebraMap (S.presheaf.stalk x) S.functionField c) = stalkToField M x c := fun _ => rfl
  refine ⟨stalkToField M x a, stalkToField_mem_point M a, stalkToField M x b, stalkToField_mem_point M b, ?_, ?_⟩
  · rw [← e]
    exact fun h => hb0 (M.bij.1 (h.trans (map_zero M.φ).symm))
  · rw [map_div₀, e, e]

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.FunctionFieldModels.NormalizedBlowupModel.NormalizationModel
