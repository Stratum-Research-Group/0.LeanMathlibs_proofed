import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CotangentHomologyValuationRing.Torsion
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CotangentHomologyValuationRing.FormallySmoothField
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CotangentHomologyValuationRing.DifferentialLift
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CotangentHomologyValuationRing.CotangentOfCover
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CotangentHomologyValuationRing.ValuationRingCotangent
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CotangentHomologyValuationRing.BaseChangeCriterion
universe u

namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.FormalSmoothness

theorem subsingleton_firstCotangentHomology_adjoin {O V L : Type u} [CommRing O] [CommRing V] [IsDomain V] [Field L] [CharZero L] [Algebra O V] [Algebra V L]
    [Algebra O L] [IsScalarTower O V L] [IsFractionRing V L] (h0 : Subsingleton (Algebra.H1Cotangent O V))
    {n : ℕ} (τ : Fin n → V) (hτ : AlgebraicIndependent O τ) :
    Subsingleton (Algebra.H1Cotangent (Algebra.adjoin O (Set.range τ)) V) := by
  have : Algebra.FormallySmooth O (Algebra.adjoin O (Set.range τ)) := .of_equiv hτ.aevalEquiv
  have hVL : Function.Injective (algebraMap V L) := IsFractionRing.injective V L
  have : IsScalarTower (Algebra.adjoin O (Set.range τ)) V L := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower O (Algebra.adjoin O (Set.range τ)) L :=
    .of_algebraMap_eq fun x => IsScalarTower.algebraMap_apply O V L x
  have : FaithfulSMul (Algebra.adjoin O (Set.range τ)) L :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (hVL.comp Subtype.val_injective)
  exact subsingleton_firstCotangentHomology_valuationRing hVL h0 (subsingleton_firstCotangentHomology_field _ L)

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.FormalSmoothness
