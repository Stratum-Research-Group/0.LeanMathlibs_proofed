import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.CoherentIdealOfIdealSheaf
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IdealSheafCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IdealSheafOfCoherentIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IdealSheafSupport
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.SchemeComparisonDefs
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IdealSheafCorrespondenceSupplement
section

universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.isNoetherianRing_intLocalizationAtPrime (p : ℕ) [Fact p.Prime] : IsNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) :=
  IsLocalization.isNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intPrimeToSubmonoid.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)
    (isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.idealSheaf_correspondence_intLocalizationAtPrime (p : ℕ) [Fact p.Prime] :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsCoherentIdealOfIdealSheaf.{u} (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ExistsIdealSheafOfCoherentIdeal.{u} (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsCosupportedInOfSupportSubset.{u} (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.SupportSubsetOfIsCosupportedIn.{u} (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) := by
  haveI hN : IsNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.isNoetherianRing_intLocalizationAtPrime.{u} p
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.isCoherentIdealOfIdealSheaf_of_isNoetherianRing _
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.existsIdealSheafOfCoherentIdeal _
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.isCosupportedInOfSupportSubset _
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.support_subset_of_isCosupportedIn _

end

end Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IdealSheafCorrespondenceSupplement
