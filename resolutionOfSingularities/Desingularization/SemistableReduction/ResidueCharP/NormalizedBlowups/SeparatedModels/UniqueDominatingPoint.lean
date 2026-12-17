import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.SeparatedModels.SeparatedModel
import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.SeparatedModels.DominatingPointOfValuationRing
import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.SeparatedModels.ValuationRingDomination
namespace Desingularization.SemistableReduction.BlowupModels
open Desingularization.SemistableReduction.SchemeModels Desingularization.RegularLocalRings Desingularization.SemistableReduction.LevelIdeals
universe u

theorem dominatingPointUnique (k : Type u) [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] :
    DominatingPointUnique vk :=
  dominatingPointUnique_of_eqOfDominatedByValuationRing k (eqOfDominatedByValuationRing k)

theorem notMemSupportOfOneMemIdeal (k : Type u) [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] :
    NotMemSupportOfOneMemIdeal vk :=
  notMemSupportOfOneMemIdeal_of_eqOfDominatedByValuationRing k (eqOfDominatedByValuationRing k)
end Desingularization.SemistableReduction.BlowupModels
