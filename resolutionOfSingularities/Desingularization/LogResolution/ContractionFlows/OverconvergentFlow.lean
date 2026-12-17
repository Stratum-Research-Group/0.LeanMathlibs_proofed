import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.ContractionFlows.SubstitutionRadius
universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

theorem overconvergentFlowOfUnitArc_of_perfectBaseField {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p] :
    OverconvergentFlowOfUnitArc k p := by
  intro P _ _ _ hBig _ σ _ _ β i lam φ _ hbdd hD hinj hF u f ρ hρ hu hf0 hf hsol h1
  exact LineSubstitution.exists_one_lt_radius_of_subst_eq hBig β i lam φ hbdd hD hinj hF u f ρ hρ hu hf0 hf hsol h1

end Desingularization.LogResolution.ArtinSchreierFlows
