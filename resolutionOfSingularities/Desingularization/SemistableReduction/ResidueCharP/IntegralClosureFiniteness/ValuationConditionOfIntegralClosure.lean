import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.IntegralClosureFiniteness
import Desingularization.SemistableReduction.ResidueCharP.SemistableBlowups.SemistableReductionImplications
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

theorem integralClosureFiniteType_iff_normalizationIsFG {C : Type u} [Field C] (vC : Valuation C NNReal) : GaussRingFiniteness.IntegralClosureFiniteType vC ↔ Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG vC :=
  Iff.rfl

def IntegralClosureFiniteOverAlgClosedFields : Prop := ∀ (C : Type u) [Field C] [IsAlgClosed C], GaussRingFiniteness.IntegralClosureFiniteOverField C

end Desingularization.SemistableReduction.LevelIdeals
