import Desingularization.Statements
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ReesBlowupCharts.QuasiExcellentFiniteType
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentFields.FieldQuasiExcellence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularFormalFibers.CriterionReduction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusFiniteRings.FrobeniusFiniteResolution

universe u

open AlgebraicGeometry IsLocalRing

namespace Desingularization.LogResolution.QuasiExcellence

def J2ResidueCharZero : Prop :=
  ∀ (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O], CharZero (ResidueField O) →
    ∀ (B : Type u) [CommRing B] [Algebra O B] [Algebra.FiniteType O B],
      IsOpen {Q : PrimeSpectrum B | IsRegularLocalRing (Localization.AtPrime Q.asIdeal)}

theorem hasFrobeniusFiniteResidueFields_of_charZero_residueField (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (h0 : CharZero (ResidueField O)) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GRingBaseChange.HasFrobeniusFiniteResidueFields O := by
  intro P _ p hp _
  exfalso
  have hpP : (p : O) ∈ P := by
    have h := CharP.cast_eq_zero P.ResidueField p
    rw [← map_natCast (algebraMap O P.ResidueField)] at h
    exact Ideal.algebraMap_residueField_eq_zero.mp h
  have hm : (p : O) ∈ maximalIdeal O := IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top ‹_›) hpP
  have h1 : residue O (p : O) = 0 := (residue_eq_zero_iff _).mpr hm
  rw [map_natCast] at h1
  exact hp.out.ne_zero (Nat.cast_eq_zero.mp h1)

theorem isQuasiExcellentRing_dvr (hJ : J2ResidueCharZero.{u}) (O : Type u) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (h0 : CharZero (ResidueField O)) : Desingularization.IsQuasiExcellentRing O := by
  haveI : CharZero O := (residue O).charZero
  exact ⟨inferInstance, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GenericRegularityOfFields.gRing_of_isDedekindDomain O, hJ O h0⟩

theorem isQuasiExcellent_of_locallyOfFiniteType (hJ : J2ResidueCharZero.{u}) (O : Type u) [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] (h0 : CharZero (ResidueField O)) (X : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of O)) [LocallyOfFiniteType f] : Desingularization.IsQuasiExcellent X :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusFiniteFiniteType.isQuasiExcellent_of_forall_finiteType_isQuasiExcellentRing O (fun B _ _ _ => Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.BlowupChartsAndQuasiExcellence.finiteTypeIsQuasiExcellentOfFrobeniusFinite O B (isQuasiExcellentRing_dvr hJ O h0)
    (hasFrobeniusFiniteResidueFields_of_charZero_residueField O h0)) X f

end Desingularization.LogResolution.QuasiExcellence

