import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HahnSeriesFields.LaurentMonomialNearOne
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HahnSeriesFields.AdjoinParameters
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ProductChartAdjoinVariables
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ResidueTrdegBound
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA} {Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X}

theorem extensionEmbedding_eq_variables (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (j : Fin (Z.m + 1)) (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b) (hf : (f : Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z j) :
    Z.Qb f = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z j := by
  refine Fin.cases (motive := fun j => (f : Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z j → Z.Qb f = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z j) (fun hf => ?_)
    (fun i hf => ?_) j hf
  · have hu : Y.u ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u] :=
      (le_sup_right : adjoin k (Set.range ![Y.u]) ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) (subset_adjoin k _ ⟨0, rfl⟩)
    rw [Z.Qb_Q ⟨Y.u, hu⟩ f (by simpa [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars] using hf.symm), Y.Q_u ⟨Y.u, hu⟩ rfl]
    simp [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars]
  · rw [Z.Qb_b i f (by simpa [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars] using hf)]
    simp [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars]

theorem norm_laurentMonomial {ι : Type} [Fintype ι] (u : ι → Ω) (e : ι → ℤ) : ‖Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial u e‖ = ∏ i, ‖u i‖ ^ e i := by
  simp only [Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial, norm_prod, norm_zpow]

end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ResidueTrdegBound
