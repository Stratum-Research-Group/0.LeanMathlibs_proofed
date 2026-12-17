import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.ValuationProperties
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarInequality.AbhyankarInequality
open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.AbhyankarIndependence

variable {k : Type u} [Field k] {L : Type u} [Field L] [Algebra k L] {v : Valuation L ℝ≥0}

theorem algebraicIndependent {r s : ℕ} {x : Fin r → L} {W : Fin s → L} (hx : IsValueIndependent k v x) (hW : IsResidueAlgIndependent k v W) :
    AlgebraicIndependent k (Sum.elim x W) :=
  Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarInequality.algebraicIndependent_union (vC := v.comap (algebraMap k L)) (v := v) (fun _ => rfl) hx hW

theorem valuationIndependent_zero (x : Fin 0 → L) : IsValueIndependent k v x := Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarInequality.isValueIndependent_zero x

theorem residuallyIndependent_zero (W : Fin 0 → L) : IsResidueAlgIndependent k v W :=
  Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarInequality.isResidueAlgIndependent_zero (vC := v.comap (algebraMap k L)) (v := v) (fun _ => rfl) W

end Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.AbhyankarIndependence
