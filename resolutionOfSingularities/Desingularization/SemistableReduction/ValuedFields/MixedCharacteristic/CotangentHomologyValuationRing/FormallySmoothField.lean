import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CotangentHomologyValuationRing.Defs
open Algebra

namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.FormalSmoothness

theorem formallySmooth_field (F K : Type*) [Field F] [Field K] [Algebra F K] [CharZero F] :
    Algebra.FormallySmooth F K := by
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' F K
  have : Algebra.IsAlgebraic (IntermediateField.adjoin F (Set.range x)) K := hx.isAlgebraic_field
  have : Algebra.IsSeparable (IntermediateField.adjoin F (Set.range x)) K := inferInstance
  exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hx.1

attribute [local instance] FractionRing.liftAlgebra in
theorem formallySmooth_of_isDomain_field (A K : Type*) [CommRing A] [IsDomain A] [Field K] [CharZero K] [Algebra A K]
    [FaithfulSMul A K] : Algebra.FormallySmooth A K := by
  have : CharZero A := by
    refine ⟨fun m n h => ?_⟩
    have := congrArg (algebraMap A K) h
    simpa using this
  have : CharZero (FractionRing A) :=
    charZero_of_injective_algebraMap (IsFractionRing.injective A (FractionRing A))
  have := formallySmooth_field (FractionRing A) K
  have : Algebra.FormallySmooth A (FractionRing A) := .of_isLocalization (nonZeroDivisors A)
  exact .comp A (FractionRing A) K

theorem subsingleton_firstCotangentHomology_field (A K : Type*) [CommRing A] [IsDomain A] [Field K] [CharZero K] [Algebra A K]
    [FaithfulSMul A K] : Subsingleton (Algebra.H1Cotangent A K) :=
  have := formallySmooth_of_isDomain_field A K
  inferInstance

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.FormalSmoothness
