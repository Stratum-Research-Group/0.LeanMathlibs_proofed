import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.ConeFaces.LaurentExpansion
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.ToricNormality
universe u

theorem adjoinInvLaurentExpansionOfMem (k : Type u) [CommRing k] : AdjoinInvLaurentExpansionOfMem k := by
  intro K K' _ _ _ _ _ _ A g hg l t
  exact exists_laurentExpansion_of_mem_adjoin_inv k K K' A g hg t

end Desingularization.LogResolution.ExistenceOfResolution.Denominators.ToricNormality
