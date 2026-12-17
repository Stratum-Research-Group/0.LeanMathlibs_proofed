import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.IdealSheafSections.BlowupModelExistence
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.NormalizedBlowupPropositions
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.FunctionFieldModels.NormalizedBlowupModel
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension hiding NormalizationFinite
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
  {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

theorem exists_isNormalizedBlowup [IsNoetherianRing k] (hNF : NormalizationIsFiniteChart k) (J : S.IdealSheafData) (hJ : J ≠ ⊥)
    (hic : ∀ x, IsIntegrallyClosed (M.point x)) :
    ∃ (W : Scheme.{u}) (_ : IsIntegral W) (M' : FunctionFieldModel W k K) (ν : W ⟶ S),
      IsNormalizedBlowup ν J ∧ IsFunctionFieldCompatible M M' ν ∧ M'.pointSpace = normalizedBlowup M.pointSpace (M.idealOfSheaf J) ∧
      ∀ w, Dominates (M'.point w) (M.point (ν.base w)) := by
  have hDU := dominatedPointUnique k
  have hPL := pointIsLocal k
  obtain ⟨S1, h1, M1, b, hb, hcb, hsp1, hd1, heq1, hiso1⟩ := exists_isBlowupAlongIdealSheaf_model M J hJ
  obtain ⟨W, hW, M', c, hfin, hcc, hsp2, hd2, hic2, -, hiso2⟩ := exists_normalization_model M1 hNF
  refine ⟨W, hW, M', c ≫ b, ⟨?_, S1, b, c, hb, rfl, hfin, ?_⟩,
    functionFieldCompatibleComp k K S S1 W M M1 M' b c hcb hcc, ?_, fun w => PullbackPrincipality.dominates_trans (hd1 (c.base w)) (hd2 w)⟩
  · intro w
    exact ⟨inferInstance, ((stalkRegularIffPoint k) K W M' w).2.2 (hic2 w)⟩
  · let U : S.Opens := ⟨(J.support : Set S)ᶜ, J.support.isClosed.isOpen_compl⟩
    have hU : ∀ x ∈ U, (1 : K) ∈ M.idealOfSheaf J (M.point x) := fun x hx => PullbackPrincipality.one_mem_idealOfSheaf_of_not_mem_support M hx
    have hI1 : IsIso (b ∣_ U) := hiso1 U hU
    have hgU : genericPoint S ∈ U := BlowupDomination.genericPoint_not_mem_support hJ
    obtain ⟨x1, hx1, -⟩ := BlowupDomination.exists_mem_preimage_of_isIso_restrict b U (genericPoint S) hgU
    let V : S1.Opens := b ⁻¹ᵁ U
    have hV : ∀ x' ∈ V, IsIntegrallyClosed (M1.point x') := fun x' hx' => by
      rw [heq1 x' (hU _ hx')]; exact hic _
    have hI2 : IsIso (c ∣_ V) := hiso2 V hV
    obtain ⟨w1, hw1, -⟩ := BlowupDomination.exists_mem_preimage_of_isIso_restrict c V x1 hx1
    exact ⟨V, V.isOpen.dense ⟨x1, hx1⟩, (c ⁻¹ᵁ V).isOpen.dense ⟨w1, hw1⟩, hI2⟩
  · have hloc : ∀ R ∈ M.pointSpace, R ∈ spec R := by rintro _ ⟨x, rfl⟩; exact hPL K S M x
    have hspan : ∀ R ∈ M.pointSpace, ∃ T ⊆ (R : Set K), M.idealOfSheaf J R = spanIn R T := by
      rintro _ ⟨x, rfl⟩
      exact ⟨PullbackPrincipality.germGenerators M J x, PullbackPrincipality.germGenerators_subset_point M J x, PullbackPrincipality.idealOfSheaf_point_eq_spanIn_germGenerators M (fun a b h => PullbackPrincipality.eq_of_point_eq M hPL hDU h) J x⟩
    rw [hsp2, hsp1, normalizedBlowupEqNormalizationBlowup k K M.pointSpace (M.idealOfSheaf J) hloc hspan]
end
end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.FunctionFieldModels.NormalizedBlowupModel

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties
universe u

theorem existsNormalizedBlowup (k : Type u) [CommRing k] [IsNoetherianRing k] (hNF : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.NormalizationIsFiniteChart k)
    (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SpecAxioms k) : ExistsNormalizedBlowup k := by
  intro K _ _ S _ M J hJ hic
  exact FunctionFieldModels.NormalizedBlowupModel.exists_isNormalizedBlowup M hNF J hJ hic

theorem existsNormalizationModel (k : Type u) [CommRing k] [IsNoetherianRing k] (hNF : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.NormalizationIsFiniteChart k) :
    ExistsNormalizationModel k := FunctionFieldModels.NormalizedBlowupModel.hasNormalizationModels_of_normalizationIsFiniteChart k hNF

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties
