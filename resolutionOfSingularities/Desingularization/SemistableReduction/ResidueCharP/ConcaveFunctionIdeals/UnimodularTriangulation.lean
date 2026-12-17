import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LevelSemistable
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.CellChartExistence
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.UniformizerCoordinateExtension
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LevelLogCoordinates
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.ConcaveFunctionIdealCoherence
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.FullDimensional
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.GoodDiscreteSubfield
import Desingularization.SemistableReduction.LevelModels.RationalCones.IdealExponentsDualCone

open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata Desingularization.SemistableReduction.KnudsenMumfordWaterman
universe u

theorem isUnimodularConcaveTriangulation_unique {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K] {V : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} {L₂ L : FunctionFieldForm g K}
    {n : ℕ} {r : Fin n → ℕ} {T : (j : Fin n) → Finset (Finset (Fin (r j) → ℤ))} {ω : (j : Fin n) → (Fin (r j) → ℤ) → ℤ}
    {c k : ℕ} {cellAt : Subalgebra g.vE.integer K → Fin n} {ev : (j : Fin n) → K → ((Fin (r j) → ℤ) →+ ℤ)}
    {𝔨 𝔨' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K} (h : IsConcaveFunctionIdeal V L₂ L T ω c k cellAt ev 𝔨) (h' : IsConcaveFunctionIdeal V L₂ L T ω c k cellAt ev 𝔨') :
    ∀ R ∈ V, 𝔨 R = 𝔨' R := by
  intro R hR
  by_cases hv : IsVertical g R
  · rw [(h R hR).2 hv, (h' R hR).2 hv]
  · rw [(h R hR).1 hv, (h' R hR).1 hv]

end Desingularization.SemistableReduction.LevelIdeals
