import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GRingsOfFiniteType.GRingsOfFiniteType
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GRingsOfFiniteType.GRingOfEssFiniteType
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CharZeroCompleteIntersection.CohenStructureTheorem
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.LocalizationQuasiExcellent
open IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GRingBaseChange

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings

theorem essFiniteTypeOverCompleteIsGRingCharZero_of_powerSeries (h : FiniteTypeOverPowerSeriesIsGRingCharZero.{u}) : EssFiniteTypeOverCompleteIsGRingCharZero.{u} := by
  intro C _ _ _ _ hC D _ _ _
  obtain ⟨m, φ, hφ, -⟩ := HironakaCharZero.cohenStructureTheoremCharZero C hC (inferInstance : CharZero (ResidueField C))
  letI : Algebra (MvPowerSeries (Fin m) (ResidueField C)) C := φ.toAlgebra
  letI : Algebra (MvPowerSeries (Fin m) (ResidueField C)) D :=
    ((algebraMap C D).comp (algebraMap (MvPowerSeries (Fin m) (ResidueField C)) C)).toAlgebra
  haveI : IsScalarTower (MvPowerSeries (Fin m) (ResidueField C)) C D :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.FiniteType (MvPowerSeries (Fin m) (ResidueField C)) C :=
    Algebra.FiniteType.of_surjective
      (Algebra.ofId (MvPowerSeries (Fin m) (ResidueField C)) C) hφ
  haveI : Algebra.EssFiniteType (MvPowerSeries (Fin m) (ResidueField C)) D :=
    Algebra.EssFiniteType.comp (MvPowerSeries (Fin m) (ResidueField C)) C D
  have hS : IsGRing (Algebra.EssFiniteType.subalgebra (MvPowerSeries (Fin m) (ResidueField C)) D) :=
    h (ResidueField C) m _
  exact ExistsBlowupRegularAtCharZeroPoints.isGRing_of_isLocalization ExistsBlowupRegularAtCharZeroPoints.completionRegularInvariantOfRingEquiv
    (Algebra.EssFiniteType.submonoid (MvPowerSeries (Fin m) (ResidueField C)) D) hS

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GRingBaseChange
