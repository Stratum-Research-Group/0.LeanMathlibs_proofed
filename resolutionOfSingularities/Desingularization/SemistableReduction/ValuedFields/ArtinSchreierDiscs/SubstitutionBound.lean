import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.ArcExistence
universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves

theorem powerSeries_subst_bound {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p] :
    ArcBoundaryCondition k p := by
  intro P _ _ _ hBig _ σ _ _ β i lam φ _ hbdd hD hinj hF u f ρ hρ hu hf0 hf hsol h1
  exact ArcZeroSet.exists_arc hBig β i lam φ hbdd hD hinj hF u f ρ hρ hu hf0 hf hsol h1

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting
