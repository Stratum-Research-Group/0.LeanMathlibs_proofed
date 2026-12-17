import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.Defs
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.FirstHomologyCotangent.Defs
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.KummerExtensions.Defs
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.FrobeniusConditions.Defs
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.DerivationsAtZero.Defs
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.WildInertia.SemistableReductionAlongTowers
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.GoodReduction

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

def HasGoodReduction {K K' : IntermediateField k Ω} (h : K ≤ K') : Prop :=
  letI := closureAlgebra w K; letI := closureAlgebra w K'; letI := valuationRingAlgebra w h
  haveI := isTower_closure w h
  CohomologicalFlatness.IsCohomologicallyFlat (valuationRingOfClosure (k := k) w) (IsAdmissibleExtension w K) (IsAdmissibleExtension w K')

def SimpleReductionComparison : Prop := ∀ (K K' : IntermediateField k Ω) (h : simpleGenerator w K K'), IsSimpleExtension w h.1

def HasGoodReductionInTower : Prop := ∀ (K K' : IntermediateField k Ω) (h : IsFieldTower w K K'), HasGoodReduction w h.le

def HasGoodReductionOnUnion : Prop := ∀ L : IntermediateField k Ω, towerUnion w L → HasGoodReduction w (le_closure L)

def SemistableModelCondition : Prop := ∀ (K K' : IntermediateField k Ω) (h : K ≤ K'), HasGoodReduction w h →
  letI := valuationRingAlgebra w h
  Module.FaithfullyFlat (IsAdmissibleExtension w K) (IsAdmissibleExtension w K')

def SemistableReductionCriterion (p : ℕ) : Prop := ∀ L : IntermediateField k Ω, AlgClosedReduction.IsAlgClosedValued (algClosure L) ∧ AlgClosedReduction.PthRoots p (algClosure L)

end

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.GoodReduction
