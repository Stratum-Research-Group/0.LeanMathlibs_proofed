import Desingularization.SemistableReduction.StableCharts.GaussExtensionCriteria
import Desingularization.SemistableReduction.StableCharts.ChartDescentAndHenselRoots
import Desingularization.SemistableReduction.StableCharts.StabilityInHenselization
import Desingularization.SemistableReduction.StableCharts.NearAutomorphisms
import Desingularization.SemistableReduction.StableCharts.ToricRefinementStability
import Desingularization.SemistableReduction.StableCharts.NormValuationCase
import Desingularization.SemistableReduction.StableCharts.ResidueProductChart
import Desingularization.SemistableReduction.StableCharts.AdjoinTupleMonomials
import Desingularization.SemistableReduction.AbhyankarInequality.Henselization
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows.LocalHenselizationToricRefinement
namespace HenselizationAlgEquiv
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem mem_henselization_adjoinTuple_of_mem {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {f : Ω} (hf : f ∈ K) :
    f ∈ Desingularization.henselization (normValuation Ω) (adjoinTuple K a) :=
  StableToricRefinement.mem_henselization_of_mem _ f ((le_sup_left : K ≤ adjoinTuple K a) hf)

theorem toAlgEquiv_mem_henselization {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} (Φ : IsometricFamily K a) {f : Ω} (hf : f ∈ K) :
    Φ.g f ∈ Desingularization.henselization (normValuation Ω) (adjoinTuple K a) := by
  have h : Φ.g f ∈ Φ.g '' Desingularization.henselization (normValuation Ω) (adjoinTuple K a) := ⟨f, mem_henselization_adjoinTuple_of_mem hf, rfl⟩
  rwa [Φ.hens_eq] at h

theorem toAlgEquiv_symm_mem_henselization {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} (Φ : IsometricFamily K a) {f : Ω} (hf : f ∈ K) :
    Φ.g.symm f ∈ Desingularization.henselization (normValuation Ω) (adjoinTuple K a) :=
  Desingularization.SemistableReduction.FormalFlows.TowerOverChart.WordEvaluation.toAlgEquiv_symm_mem_henselization Φ (mem_henselization_adjoinTuple_of_mem hf)

end HenselizationAlgEquiv
end Desingularization.SemistableReduction.FormalFlows
