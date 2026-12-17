import Desingularization.SemistableReduction.StableCharts.GaussExtensionCriteria
import Desingularization.SemistableReduction.StableCharts.ChartDescentAndHenselRoots
import Desingularization.SemistableReduction.StableCharts.LocalHenselizationClosure
import Desingularization.SemistableReduction.StableCharts.HenselianRoots
import Desingularization.SemistableReduction.StableCharts.HenselizationSubalgebras
import Desingularization.SemistableReduction.ChartsOfValuations.NewtonIteration
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace AdjoinTupleHenselization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem essFiniteType_adjoinTuple {F : IntermediateField k Ω} (hF : Algebra.EssFiniteType k F) {N : ℕ} (a : Fin N → Ω) :
    Algebra.EssFiniteType k (adjoinTuple F a) := by
  classical
  rw [IntermediateField.essFiniteType_iff] at hF ⊢
  obtain ⟨t, ht⟩ := hF
  refine ⟨t ∪ Finset.univ.image a, ?_⟩
  rw [Finset.coe_union, IntermediateField.adjoin_union, ht]
  simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ]

end AdjoinTupleHenselization
end Desingularization.SemistableReduction.FormalFlows
