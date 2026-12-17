import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ToroidalChart
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.WeightedCenterIdeal
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.ClosureIdealCoherence
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.KrullAndRankOneHypotheses
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.DiscreteSubfieldLevels
noncomputable section
open scoped BigOperators Pointwise
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.LocalIdealGenerators
universe u

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk}

def uniformizerInteger (L₀ : DiscreteSubfield g) : L₀.valuation.integer := ⟨L₀.subfieldUniformizer, (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.lt (vk := L₀.valuation)).le⟩

theorem uniformizer_eq_algebraMap (L₀ : DiscreteSubfield g) (Ks : Type u) [Field Ks] [Algebra L₀.E Ks] :
    uniformizer L₀ Ks = algebraMap L₀.valuation.integer Ks (uniformizerInteger L₀) := rfl

end

end Desingularization.SemistableReduction.LevelIdeals
