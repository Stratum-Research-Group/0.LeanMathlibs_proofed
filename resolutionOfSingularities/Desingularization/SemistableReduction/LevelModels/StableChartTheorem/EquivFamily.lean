import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.IsometricFamily
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ParameterFamilies
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelSubrings.DefinitionEquivalences

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω}

theorem normValuation_eq : Desingularization.SemistableReduction.LevelSubrings.normValuation Ω = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω := rfl

theorem adjoinRange_eq_adjoinParams (K : IntermediateField k Ω) (a : Fin N → Ω) : Desingularization.SemistableReduction.LevelSubrings.adjoinRange K a = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a := rfl

theorem henselization_eq_localHenselization (B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω) :
    Desingularization.SemistableReduction.LevelSubrings.henselization B = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.localHenselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) B := rfl

def toEquivFamily (Φ : Desingularization.SemistableReduction.LevelSubrings.IsometricFamily K a) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a := ⟨Φ.g, Φ.iso, Φ.map_param, Φ.hens_eq⟩

def ofEquivFamily (Φ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a) : Desingularization.SemistableReduction.LevelSubrings.IsometricFamily K a := ⟨Φ.g, Φ.iso, Φ.map_param, Φ.hens_eq⟩

@[simp] theorem toEquivFamily_aut (Φ : Desingularization.SemistableReduction.LevelSubrings.IsometricFamily K a) : (toEquivFamily Φ).g = Φ.g := rfl
@[simp] theorem ofEquivFamily_equiv (Φ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a) : (ofEquivFamily Φ).g = Φ.g := rfl
@[simp] theorem ofEquivFamily_toEquivFamily (Φ : Desingularization.SemistableReduction.LevelSubrings.IsometricFamily K a) : ofEquivFamily (toEquivFamily Φ) = Φ := rfl
@[simp] theorem toEquivFamily_ofEquivFamily (Φ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a) : toEquivFamily (ofEquivFamily Φ) = Φ := rfl

end Desingularization.SemistableReduction.LevelSubrings.DefinitionEquivalences
