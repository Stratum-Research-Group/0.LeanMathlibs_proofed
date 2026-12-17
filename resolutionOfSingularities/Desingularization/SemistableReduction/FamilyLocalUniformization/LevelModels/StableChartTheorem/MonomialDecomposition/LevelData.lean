import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.MonomialDecomposition.DivisorOfMonomialAlgClosed
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.LevelFormCondition
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationCharts.ChartLevels
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

variable {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) {Ω : Type u} [Field Ω] [Algebra g.Eb Ω] (w : Valuation Ω ℝ≥0)

structure LevelData {K : IntermediateField g.Eb Ω} (C : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart w K) where
  L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K
  R' : Subalgebra g.vE.integer K
  Cg : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R' (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g K R')
  same : ∀ f : K, f ∈ R' ↔ (f : Ω) ∈ C.R
  funF : Desingularization.SemistableReduction.LevelSubrings.IsFunctionField g K
  vert : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R'
  pt : Desingularization.SemistableReduction.LevelSubrings.IsPointDefinedOver L R'
  eLev : ∀ i, (Cg.e i : K) ∈ Set.range L.incl
  yLev : ∀ i, Cg.y i ∈ Set.range L.incl
  WLev : ∀ i, Cg.W i ∈ Set.range L.incl
  tLev : ∀ s i, ((Cg.t s i : g.Eb)) ∈ L.E
  eX : ∀ i, ∃ j, (((Cg.e i : K)) : Ω) = C.x j
  piLev : C.π ∈ L.E

def ChartElementsHaveLevel : Prop :=
  w.comap (algebraMap g.Eb Ω) = g.vE → ∀ (K : IntermediateField g.Eb Ω) (C : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart w K) (f : K), (f : Ω) ∈ C.R →
    ∃ D : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationCharts.ChartLevels.LevelData g w C, f ∈ Set.range D.L.incl

def MonomialOfDvdUniformizerPow : Prop :=
  ∀ (K : IntermediateField g.Eb Ω) (C : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart w K) (D : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationCharts.ChartLevels.LevelData g w C) (fs : D.L.formField), ((D.L.incl fs : K) : Ω) ∈ C.R →
    (∃ h ∈ C.R, ∃ N : ℕ, ((D.L.incl fs : K) : Ω) * h = algebraMap g.Eb Ω C.π ^ N) →
    fs ∈ Desingularization.LogRegularModels.monomials D.L.uniformizerIdeal (D.L.comapSubalgebra D.R')

end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationCharts.ChartLevels
