import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.RegularOfFormallySmoothResidueField
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.FieldFormallySmooth
import Mathlib.RingTheory.Smooth.Field
import Mathlib.Algebra.Algebra.Rat
open IsLocalRing

universe u v

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.FormallySmoothRegularity

theorem formallySmooth_rat_of_charZero (L : Type*) [Field L] [CharZero L] (i : Algebra ℚ L) : @Algebra.FormallySmooth ℚ L _ _ i := by
  letI := i
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ L
  have := hs.isAlgebraic_field
  have : Algebra.IsSeparable (IntermediateField.adjoin ℚ (Set.range ((↑) : s → L))) L :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hs.1

theorem isRegularLocalRing_of_formallySmooth (K : Type*) [Field K] (C : Type v) [CommRing C] [IsLocalRing C] [IsNoetherianRing C]
    [Algebra K C] [Algebra.FormallySmooth K C] : IsRegularLocalRing C := by
  rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | hp
  · have : Fact (ringChar K).Prime := ⟨hp⟩
    letI : Algebra (ZMod (ringChar K)) K := ZMod.algebra K _
    letI : Algebra (ZMod (ringChar K)) C :=
      ((algebraMap K C).comp (algebraMap (ZMod (ringChar K)) K)).toAlgebra
    haveI : IsScalarTower (ZMod (ringChar K)) K C := IsScalarTower.of_algebraMap_eq' rfl
    haveI : Algebra.FormallySmooth (ZMod (ringChar K)) K := PolydiscFrobeniusLift.fieldFormallySmoothOverZMod (ringChar K) K
    haveI : Algebra.FormallySmooth (ZMod (ringChar K)) C := Algebra.FormallySmooth.comp _ K _
    haveI : Algebra.FormallySmooth (ZMod (ringChar K)) (ResidueField C) :=
      PolydiscFrobeniusLift.fieldFormallySmoothOverZMod (ringChar K) (ResidueField C)
    exact isRegularLocalRing_of_residueField_formallySmooth (ZMod (ringChar K)) C
  · have : CharP K 0 := hp ▸ ringChar.charP K
    have : CharZero K := CharP.charP_to_charZero K
    letI : Algebra ℚ C := ((algebraMap K C).comp (algebraMap ℚ K)).toAlgebra
    haveI : IsScalarTower ℚ K C := IsScalarTower.of_algebraMap_eq' rfl
    haveI := formallySmooth_rat_of_charZero K inferInstance
    haveI : Algebra.FormallySmooth ℚ C := Algebra.FormallySmooth.comp ℚ K C
    haveI : CharZero (ResidueField C) := algebraRat.charZero (ResidueField C)
    refine @isRegularLocalRing_of_residueField_formallySmooth ℚ _ C _ _ _ _ _ ?_
    exact formallySmooth_rat_of_charZero (ResidueField C) _

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.FormallySmoothRegularity
