import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.StratumValuation
import Desingularization.SemistableReduction.GroundFieldChange.StrataComplex.StratumDescentOfGoodLevel

open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent
open Desingularization.SemistableReduction.LevelSubrings Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
universe u
section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem uniformizerPrime_of_isPoint (hCD : LogCoordDescendsToLevel.{u}) [IsAlgClosed kk] [CharZero kk] [CharZero g.Eb] (h : PropertiesAtAllLevels g) (L : FunctionFieldForm g K)
    (hFP : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata.FaceRadicalPrime L.valuation) (hCF : FaceIdealPrime L.valuation)
    (R : Subalgebra g.vE.integer K) (hF : IsFunctionField g K) (hV : IsVertical g R) (hP : IsPointDefinedOverForm L R) (hGL : HasLogCoordOfLevel L R)
    (hpt : IsPoint (L.restrictSubalgebra R)) : LevelStratumIdealIsPrime L R := by
  obtain ⟨C, he, hy, hW, ht⟩ := hGL
  obtain ⟨C', -⟩ := hCD kk g K L R hF hV hP C he hy hW ht
  have hp : ∀ A : Subalgebra L.valuation.integer L.FormField, L.uniformizerForm ∈ A :=
    fun A => A.algebraMap_mem (⟨L.subfieldUniformizer, L.lt.le⟩ : L.valuation.integer)
  have hO := h.openE L.toDiscreteSubfieldOver
  have hΛ := h.inf L.toDiscreteSubfieldOver
  refine stratum_isPrime (LogChartAxioms.specLocalizationProperties L.valuation hO hΛ) (LogChartAxioms.logChartNearGoodPoint L.valuation hO hΛ)
    (LogChartAxioms.monomialEqUnitMulTerm L.valuation hO hΛ) (LogChartAxioms.termMemMonomialsAndNonUnitIff L.valuation hO hΛ) hFP hCF L.uniformizerIdeal
    (fun A _ => ⟨{L.uniformizerForm}, Set.finite_singleton _, Set.singleton_subset_iff.2 (hp A), fun _ _ => rfl⟩)
    (L.restrictSubalgebra R) hpt ?_ C'
  intro x hx
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hx
  rw [Subalgebra.smul_def]
  exact (L.restrictSubalgebra R).mul_mem b.2 (hp _)

end
end Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent
