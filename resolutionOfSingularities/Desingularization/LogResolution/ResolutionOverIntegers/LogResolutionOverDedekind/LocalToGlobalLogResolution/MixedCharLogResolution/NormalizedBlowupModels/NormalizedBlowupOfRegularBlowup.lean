import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.IdealSheafSections.NormalizedBlowupExistence
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.StrictTransformProperties
import Desingularization.LogResolution.FunctionFieldModels.RegularIsNormal
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.NormalizationPoint

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.FunctionFieldModels.NormalizedBlowupModel

theorem normalization_pointSpace_eq_of_isIntegrallyClosed {k K : Type u} [CommRing k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)
    (h : ∀ x, IsIntegrallyClosed (M.point x)) : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.normalization M.pointSpace = M.pointSpace := by
  have hn : ∀ x, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (M.point x) = M.point x := fun x => le_antisymm
    (fun z hz => NormalizationModel.mem_of_isIntegral_of_isIntegrallyClosed (NormalizationModel.isFractionField_point M x) (h x) z (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.mem_normalization.1 hz))
    (fun z hz => Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.mem_normalization.2 (isIntegral_algebraMap (x := (⟨z, hz⟩ : M.point x))))
  ext R'
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, hs, hd⟩
    rw [hn x] at hs
    exact ⟨x, (NormalizationModel.eq_of_mem_spec_of_dominates (NormalizationModel.isLocalSubalgebra_point M x) hs hd).symm⟩
  · rintro ⟨x, rfl⟩
    refine ⟨_, ⟨x, rfl⟩, ?_, LocalPointDomination.dominates_refl _⟩
    rw [hn x]
    exact pointIsLocal k K S M x

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.NormalizationPoint

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.FunctionFieldModels.NormalizedBlowupModel

theorem normalizedBlowupOfRegularBlowup (k : Type u) [CommRing k] [IsNoetherianRing k] (_hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SpecAxioms k)
    (_hNF : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.NormalizationIsFiniteChart k) : NormalizedBlowupOfRegularBlowup k := by
  intro K _ _ S W _ _ M ν J hJ hf hreg _
  have hDU := dominatedPointUnique k
  have hPL := pointIsLocal k
  have := M.ft
  have hN : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian M.s
  have hprop : IsProper ν := Desingularization.Blowup.isProper_of_isBlowupAlongIdealSheaf hf
  have hsupp : (J.support : Set S) ≠ Set.univ := fun h =>
    BlowupDomination.genericPoint_not_mem_support hJ (by rw [← SetLike.mem_coe, h]; trivial)
  obtain ⟨-, U0, hU0, -, hiso⟩ := Desingularization.Blowup.isIntegral_and_exists_dense_isIso_restrict S W ν J hf hsupp
  have := hiso
  have hsp : (BlowupDomination.modelOfIsIsoOnDense M ν U0 hU0).pointSpace = Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.blowup M.pointSpace (M.idealOfSheaf J) :=
    Set.Subset.antisymm (BlowupDomination.pointSpace_subset_blowup M _ U0 hU0 hDU hPL J hf) (BlowupDomination.blowup_subset_pointSpace M _ U0 hU0 hDU hPL J hf)
  have hic : ∀ w, IsIntegrallyClosed ((BlowupDomination.modelOfIsIsoOnDense M ν U0 hU0).point w) := fun w => by
    have := hreg w
    exact ((stalkRegularIffPoint k) K W (BlowupDomination.modelOfIsIsoOnDense M ν U0 hU0) w).2.1 (Desingularization.LogResolution.SchemeModels.IsIntegrallyClosedOfIsRegular.isIntegrallyClosed_of_isRegularLocalRing _)
  refine ⟨BlowupDomination.modelOfIsIsoOnDense M ν U0 hU0, BlowupDomination.isFunctionFieldCompatible_modelOfIsIsoOnDense M _ U0 hU0, BlowupDomination.dominates_modelOfIsIsoOnDense_point M _ U0 hU0, ?_,
    fun w hw => BlowupDomination.point_eq_of_one_mem_idealOfSheaf M _ U0 hU0 hDU hPL J hf w (PullbackPrincipality.one_mem_idealOfSheaf_of_not_mem_support M hw)⟩
  have hloc : ∀ R ∈ M.pointSpace, R ∈ spec R := by rintro _ ⟨x, rfl⟩; exact hPL K S M x
  have hspan : ∀ R ∈ M.pointSpace, ∃ T ⊆ (R : Set K), M.idealOfSheaf J R = spanIn R T := by
    rintro _ ⟨x, rfl⟩
    exact ⟨PullbackPrincipality.germGenerators M J x, PullbackPrincipality.germGenerators_subset_point M J x, PullbackPrincipality.idealOfSheaf_point_eq_spanIn_germGenerators M (fun a b h => PullbackPrincipality.eq_of_point_eq M hPL hDU h) J x⟩
  rw [normalizedBlowupEqNormalizationBlowup k K M.pointSpace (M.idealOfSheaf J) hloc hspan, ← hsp, NormalizationPoint.normalization_pointSpace_eq_of_isIntegrallyClosed _ hic]

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties
