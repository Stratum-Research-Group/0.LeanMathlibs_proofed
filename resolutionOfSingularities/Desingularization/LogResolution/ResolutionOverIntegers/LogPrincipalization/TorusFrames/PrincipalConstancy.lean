import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.TorusFrameDescentConditions
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.UntiltFieldNormSeparation
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.UntiltPoint
universe u

namespace BaseRestriction
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

lemma exists_chart_of_isNormalVariety {X : PointSpace Λ K} (hX : IsNormalVariety X) :
    ∀ R ∈ X, ∃ Ch : Subalgebra Λ K, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart Ch ∧ R ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec Ch ∧ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec Ch ⊆ X := by
  obtain ⟨⟨s, -, -, hs, hXs⟩, -⟩ := hX
  intro R hR
  rw [hXs] at hR
  simp only [Set.mem_iUnion] at hR
  obtain ⟨A, hA, hRA⟩ := hR
  refine ⟨A, hs A hA, hRA, ?_⟩
  rw [hXs]
  exact Set.subset_biUnion_of_mem hA

end BaseRestriction

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
