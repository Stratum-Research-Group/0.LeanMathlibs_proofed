import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.EtaleMonomialNeighborhoodConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsStandardEtaleGenerator.StandardEtaleGenerator
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LocalizationAtUniquePrimeIsEtale.LocalizationAtUniquePrimeIsEtale
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularityDescendsAlongFlat.FlatDescentOfRegularity
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncDescentAlongUnramified
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.FlatUnramifiedLocalization
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UniquePrimeEtaleCondition
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.StrictNormalCrossingsDescentSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LocalDataRegular
open IsLocalRing

section

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ResidueFieldMap.residue_map_bijective_of_surjective {O A : Type u} [CommRing O] [IsLocalRing O] [CommRing A] [IsLocalRing A] [Algebra O A]
    [IsLocalHom (algebraMap O A)]
    (h : Function.Surjective (algebraMap O (ResidueField A) ∘ fun x => x)) :
    Function.Bijective (ResidueField.map (algebraMap O A)) := by
  refine ⟨(ResidueField.map (algebraMap O A)).injective, fun y => ?_⟩
  obtain ⟨o, ho⟩ := h y
  refine ⟨residue O o, ?_⟩
  rw [ResidueField.map_residue, ← ho]
  simp [IsScalarTower.algebraMap_apply O A (ResidueField A)]

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.local_data_regular_of_descent (hE : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LocalizationAtUniquePrimeIsEtale.{u}) (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncDescendsAlongUnramified.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularMonomialDescendsFromUniquePrime.{u} := by
  intro O B K L C _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ VC q _ s x' α' π₀ h1 h2 h3 h4 h5 hreg hx hα hπ hdist
  obtain ⟨hloc, hflat, hfu, hm, hres⟩ := hE O B K L C VC q h1 h2 h3 h4 h5
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing O B
  have := hloc
  have := hflat
  have := hfu
  have := hreg
  exact hB O (Localization.AtPrime q) s x' α' π₀ hm (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ResidueFieldMap.residue_map_bijective_of_surjective hres) hx hα hπ hdist

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.local_data_regular : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularMonomialDescendsFromUniquePrime.{u} :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.local_data_regular_of_descent (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.unique_prime_over_etale _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.existsStandardEtaleGenerator _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.standardEtaleLocalizationIsFlatUnramified) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.sncDescendsAlongUnramified_of_regularityDescendsAlongFlat _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.regularityDescendsAlongFlat)

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LocalDataRegular
