import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.IdealSheafSections.BlowupPointSpace
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.IdealSheafSections.NormalizationModelExistence
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.IdealSheafSections.NormalizedBlowupEqNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.IdealSheafSections.DominatedPointUniqueness
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.FunctionFieldModels.NormalizedBlowupModel
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension hiding NormalizationFinite
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
  {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

theorem exists_isBlowupAlongIdealSheaf_model [IsNoetherianRing k] (J : S.IdealSheafData) (hJ : J ≠ ⊥) :
    ∃ (S' : Scheme.{u}) (_ : IsIntegral S') (M' : FunctionFieldModel S' k K) (b : S' ⟶ S),
      Desingularization.Blowup.IsBlowupAlongIdealSheaf b J ∧ IsFunctionFieldCompatible M M' b ∧ M'.pointSpace = blowup M.pointSpace (M.idealOfSheaf J) ∧
      (∀ x', Dominates (M'.point x') (M.point (b.base x'))) ∧
      (∀ x', (1 : K) ∈ M.idealOfSheaf J (M.point (b.base x')) → M'.point x' = M.point (b.base x')) ∧
      ∀ V : S.Opens, (∀ x ∈ V, (1 : K) ∈ M.idealOfSheaf J (M.point x)) → IsIso (b ∣_ V) := by
  have hDU := dominatedPointUnique k
  have hPL := pointIsLocal k
  have := M.ft
  have hN : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian M.s
  have hf := Desingularization.Blowup.blowup.isBlowupAlongIdealSheaf_proj J
  have hprop : IsProper (Desingularization.Blowup.blowup.proj J) := Desingularization.Blowup.isProper_of_isBlowupAlongIdealSheaf hf
  have hsupp : (J.support : Set S) ≠ Set.univ := fun h =>
    BlowupDomination.genericPoint_not_mem_support hJ (by rw [← SetLike.mem_coe, h]; trivial)
  obtain ⟨hint, U0, hU0, -, hiso⟩ :=
    Desingularization.Blowup.isIntegral_and_exists_dense_isIso_restrict S (Desingularization.Blowup.blowup J) (Desingularization.Blowup.blowup.proj J) J hf hsupp
  have := hint
  have := hiso
  exact ⟨Desingularization.Blowup.blowup J, hint, BlowupDomination.modelOfIsIsoOnDense M (Desingularization.Blowup.blowup.proj J) U0 hU0,
    Desingularization.Blowup.blowup.proj J, hf,
    BlowupDomination.isFunctionFieldCompatible_modelOfIsIsoOnDense M _ U0 hU0,
    Set.Subset.antisymm (BlowupDomination.pointSpace_subset_blowup M _ U0 hU0 hDU hPL J hf)
      (BlowupDomination.blowup_subset_pointSpace M _ U0 hU0 hDU hPL J hf),
    BlowupDomination.dominates_modelOfIsIsoOnDense_point M _ U0 hU0, fun x' h1 => BlowupDomination.point_eq_of_one_mem_idealOfSheaf M _ U0 hU0 hDU hPL J hf x' h1,
    fun V hV => BlowupDomination.isIso_restrict_of_one_mem_idealOfSheaf M _ hDU hPL J hf V hV⟩

theorem exists_normalization_model (hNF : NormalizationIsFiniteChart k) :
    ∃ (S' : Scheme.{u}) (_ : IsIntegral S') (M' : FunctionFieldModel S' k K) (f : S' ⟶ S),
      IsFinite f ∧ IsFunctionFieldCompatible M M' f ∧ M'.pointSpace = Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.normalization M.pointSpace ∧ (∀ x', Dominates (M'.point x') (M.point (f.base x'))) ∧
      (∀ x', IsIntegrallyClosed (M'.point x')) ∧
      (∀ x', IsIntegrallyClosed (M.point (f.base x')) → M'.point x' = M.point (f.base x')) ∧
      ∀ V : S.Opens, (∀ x ∈ V, IsIntegrallyClosed (M.point x)) → IsIso (f ∣_ V) := by
  have := M.sep
  have : QuasiSeparatedSpace S := quasiSeparatedSpace_of_quasiSeparated M.s
  have hfin := NormalizationModel.isFinite_fromNormalization M hNF
  refine ⟨NormalizationModel.normalization S, inferInstance, NormalizationModel.normalizationModel M hNF, NormalizationModel.fromNormalization S, hfin,
    fun x' a => NormalizationModel.normalizationFunctionFieldHom_comp_stalkMap M x' a, ?_,
    NormalizationModel.normalizationModel_point_dominates M hNF, NormalizationModel.isIntegrallyClosed_normalizationModel_point M hNF, NormalizationModel.normalizationModel_point_eq_of_isIntegrallyClosed M hNF, NormalizationModel.isIso_fromNormalization_restrict M hNF⟩
  ext R'
  constructor
  · rintro ⟨x', rfl⟩
    exact ⟨_, ⟨NormalizationModel.fromNormalization S x', rfl⟩, NormalizationModel.normalizationModel_point_mem_spec_normalization M hNF x', NormalizationModel.normalizationModel_point_dominates M hNF x'⟩
  · intro h
    obtain ⟨x', hx'⟩ := NormalizationModel.exists_normalizationModel_point_eq_of_mem_normalization M hNF R' h
    exact ⟨x', hx'⟩
end
end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.FunctionFieldModels.NormalizedBlowupModel
