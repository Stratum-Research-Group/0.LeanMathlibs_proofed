import Desingularization.Statements
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ReesBlowupCharts.QuasiExcellentFiniteType
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentFields.FieldQuasiExcellence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentFields.QuasiExcellentField
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularFormalFibers.CriterionReduction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusFiniteRings.FrobeniusFiniteResolution
import Desingularization.LogResolution.QuasiExcellentResidueCharZero

universe u

open AlgebraicGeometry IsLocalRing

namespace Desingularization.LogResolution.OpenRegularLocusOverDvr

theorem genReg_of_uniformiser_eq_zero (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (h0 : CharZero (ResidueField O)) (D : Type u) [CommRing D] [IsDomain D] [Algebra O D]
    [Algebra.FiniteType O D] (π : O) (hπ : Irreducible π) (hD : algebraMap O D π = 0) :
    ∃ U : Set (PrimeSpectrum D), IsOpen U ∧ U.Nonempty ∧ U ⊆ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers.regularLocus D := by
  have hm : maximalIdeal O = Ideal.span {π} := (IsDiscreteValuationRing.irreducible_iff_uniformizer π).1 hπ
  have hk : ∀ a ∈ maximalIdeal O, algebraMap O D a = 0 := by
    intro a ha
    rw [hm, Ideal.mem_span_singleton] at ha
    obtain ⟨c, rfl⟩ := ha
    rw [map_mul, hD, zero_mul]
  let ψ : ResidueField O →+* D := Ideal.Quotient.lift (maximalIdeal O) (algebraMap O D) hk
  let _ : Algebra (ResidueField O) D := ψ.toAlgebra
  have : IsScalarTower O (ResidueField O) D := IsScalarTower.of_algebraMap_eq fun a =>
    (Ideal.Quotient.lift_mk (maximalIdeal O) (algebraMap O D) hk).symm
  have : Algebra.FiniteType (ResidueField O) D := Algebra.FiniteType.of_restrictScalars_finiteType O _ D
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GenericRegularityOfFields.hasGenericRegularity_of_perfectField (ResidueField O) D

theorem j2ResidueCharZero : Desingularization.LogResolution.QuasiExcellence.J2ResidueCharZero.{u} := by
  intro O _ _ _ h0 B _ _ _
  have : CharZero O := (residue O).charZero
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing O B
  refine Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers.nagataCriterionOpenRegularLocus B fun P _ => ?_
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have : Algebra.FiniteType O (B ⧸ P) := Algebra.FiniteType.trans (S := B) inferInstance inferInstance
  by_cases hD : algebraMap O (B ⧸ P) π = 0
  · exact genReg_of_uniformiser_eq_zero O h0 (B ⧸ P) π hπ hD
  · exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers.RegularLocusOpen.isOpen_regularLocus_of_charZero O (B ⧸ P) π hπ hD

theorem isQuasiExcellentRing_dvr (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (h0 : CharZero (ResidueField O)) : Desingularization.IsQuasiExcellentRing O :=
  Desingularization.LogResolution.QuasiExcellence.isQuasiExcellentRing_dvr j2ResidueCharZero O h0

theorem isQuasiExcellent_of_locallyOfFiniteType (O : Type u) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (h0 : CharZero (ResidueField O)) (X : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of O)) [LocallyOfFiniteType f] : Desingularization.IsQuasiExcellent X :=
  Desingularization.LogResolution.QuasiExcellence.isQuasiExcellent_of_locallyOfFiniteType j2ResidueCharZero O h0 X f

end Desingularization.LogResolution.OpenRegularLocusOverDvr

