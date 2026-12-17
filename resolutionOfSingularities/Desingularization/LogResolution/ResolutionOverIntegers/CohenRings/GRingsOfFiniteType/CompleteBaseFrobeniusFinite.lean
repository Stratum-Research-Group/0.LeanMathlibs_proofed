import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GRingsOfFiniteType.GRingsOfFiniteType
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GRingsOfFiniteType.GRingOfEssFiniteType
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.BaseRingProperties.GRing
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FrobeniusLiftBasePowerSeries
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.ResolutionOfFrobeniusFiniteResidues
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusFinitenessComparison.PBasisComparison
open IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GRingBaseChange

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings

theorem essFiniteTypeOverCompleteIsGRingFrobeniusFinite : EssFiniteTypeOverCompleteIsGRingFrobeniusFinite.{u} := by
  intro p _ C _ _ _ _ hC hF D _ _ _
  obtain ⟨m, O, _, _, _, hO, φ, hφ⟩ := CohenStructureAndGRings.cohenStructureTheorem p C hC hF
  obtain ⟨e, sb, hsb⟩ := (QuasiExcellentResolution.EmbeddedResolutionComparison.hasFinitePBasis_iff_isFrobeniusFinite p (ResidueField C)).2 hF
  obtain ⟨_, red, s, φ', -, hB⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsFrobeniusLiftBasePowerSeries p (ResidueField C) e sb hsb O hO m
  have hQ := DoubleChartCorrespondence.finiteTypeQuasiExcellent_of_frobeniusLiftBase hB
  letI : Algebra (MvPowerSeries (Fin m) O) C := φ.toAlgebra
  letI : Algebra (MvPowerSeries (Fin m) O) D :=
    ((algebraMap C D).comp (algebraMap (MvPowerSeries (Fin m) O) C)).toAlgebra
  haveI : IsScalarTower (MvPowerSeries (Fin m) O) C D :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.FiniteType (MvPowerSeries (Fin m) O) C :=
    Algebra.FiniteType.of_surjective (Algebra.ofId (MvPowerSeries (Fin m) O) C) hφ
  haveI : Algebra.EssFiniteType (MvPowerSeries (Fin m) O) D :=
    Algebra.EssFiniteType.comp (MvPowerSeries (Fin m) O) C D
  have hS : IsQuasiExcellentCommRing
      (Algebra.EssFiniteType.subalgebra (MvPowerSeries (Fin m) O) D) := hQ _
  exact ExistsBlowupRegularAtCharZeroPoints.isGRing_of_isLocalization ExistsBlowupRegularAtCharZeroPoints.completionRegularInvariantOfRingEquiv
    (Algebra.EssFiniteType.submonoid (MvPowerSeries (Fin m) O) D) hS.2.1

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GRingBaseChange
