import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentFields.FieldQuasiExcellence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularFormalFibers.GeometricRegularityRingEquiv
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GenericRegularityOfFields

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings

theorem jTwo_ulift_int : HasOpenRegularLocusOfFiniteType.{u} (ULift.{u} ℤ) := by
  intro B _ _ _
  have := IsScalarTower.of_algebraMap_eq (R := ℤ) (S := ULift.{u} ℤ) (A := B)
    (fun x => by rw [eq_intCast, eq_intCast (algebraMap ℤ (ULift.{u} ℤ)), map_intCast])
  have : Algebra.FiniteType ℤ (ULift.{u} ℤ) :=
    Algebra.FiniteType.of_surjective (Algebra.ofId ℤ (ULift.{u} ℤ)) (fun x => ⟨x.down, by ext; simp⟩)
  have : Algebra.FiniteType ℤ B := Algebra.FiniteType.trans (S := ULift.{u} ℤ) inferInstance inferInstance
  exact UntiltLogChart.OpennessOfRegularLocus.isOpen_regularLocus_of_finiteType UntiltLogChart.ChartDistanceProperties.isOpen_regularLocus_of_finiteType_int B

theorem isQuasiExcellentRing_ulift_int : IsQuasiExcellentCommRing (ULift.{u} ℤ) := by
  let eZ : ℤ ≃+* ULift.{u} ℤ := (ULift.ringEquiv : ULift.{u} ℤ ≃+* ℤ).symm
  have : IsDomain (ULift.{u} ℤ) := eZ.symm.toMulEquiv.isDomain
  have : IsPrincipalIdealRing (ULift.{u} ℤ) :=
    IsPrincipalIdealRing.of_surjective (eZ : ℤ →+* ULift.{u} ℤ) eZ.surjective
  have : CharZero (ULift.{u} ℤ) :=
    charZero_of_injective_ringHom (f := (eZ : ℤ →+* ULift.{u} ℤ)) eZ.injective
  have : IsNoetherianRing (ULift.{u} ℤ) := isNoetherianRing_of_ringEquiv ℤ eZ
  exact ⟨inferInstance, gRing_of_isDedekindDomain _, jTwo_ulift_int⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GenericRegularityOfFields
