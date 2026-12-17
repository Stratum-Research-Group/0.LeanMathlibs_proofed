import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionData.AlgClosedCountableValuedCase
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionData.ChartOverAlgClosedCountableValued
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.CountableValuedDensity.ValuationIndependentMorphism
open scoped NNReal
open KaehlerDifferential
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ValuationTransfer

open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications Desingularization.SemistableReduction.RegularModels.MixedCharacteristic

section
variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} [Tilting.MixedCharValuedField p w]

theorem comparison_eq_zero (z : Tilting.tiltMaximalIdeal p w) : comparison p (Tilting.untiltField p w) 0 z = Tilting.untiltField p w z := by
  unfold ReductionImplications.comparison
  rw [root_eq, TiltOfAlgebraicClosure.pthRoot_zero]

theorem shift_add (x y : Tilting.tiltMaximalIdeal p w) (hx : Tilting.tiltFieldValuation p w x ≤ 1) (hy : Tilting.tiltFieldValuation p w y ≤ 1) :
    w (Tilting.untiltField p w (x + y) - (Tilting.untiltField p w x + Tilting.untiltField p w y)) ≤ w (p : Ω) :=
  (TiltOfAlgebraicClosure.isTilt p w).add_le x y hx hy

theorem exists_function [CharZero k] [IsAlgClosed Ω] {K : IntermediateField k Ω} {n : ℕ} {E : ℝ≥0} {τ : Fin n → Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications.valuationRing w K}
    {τf : Fin n → Tilting.tiltMaximalIdeal p w} {LL Lf : IntermediateField (TiltOfAlgebraicClosure.completedAlgebraicClosureTilt p w k) (Tilting.tiltMaximalIdeal p w)}
    (hsh : ∀ i, Tilting.untiltField p w (τf i) = τ i) (hT : TiltingDatum p w (Tilting.tiltFieldValuation p w) (Tilting.untiltField p w) E K τf LL)
    (hle : Lf ≤ LL) (z : (restrict (Tilting.tiltFieldValuation p w) Lf).integer) :
    ∃ a : K, w (Tilting.untiltField p w ((z : Lf) : Tilting.tiltMaximalIdeal p w) - (a : Ω)) ≤ NNReal.sqrt (w (p : Ω)) := by
  have h1 : Tilting.tiltFieldValuation p w ((z : Lf) : Tilting.tiltMaximalIdeal p w) ≤ 1 := z.2
  obtain ⟨a, ha, h⟩ := ((hT.ring _ h1).1 (hle z.1.2)).2 0
  have hlev : level p (Tilting.untiltField p w) K τf 0 ≤ K := by
    refine sup_le le_rfl (IntermediateField.adjoin_le_iff.2 ?_)
    rintro _ ⟨i, rfl⟩
    change comparison p (Tilting.untiltField p w) 0 (τf i) ∈ K
    rw [comparison_eq_zero, hsh]
    exact (τ i).2.1
  rw [comparison_eq_zero] at h
  exact ⟨⟨a, hlev ha⟩, NNReal.le_sqrt_iff_sq_le.2 h⟩

end
end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ValuationTransfer
