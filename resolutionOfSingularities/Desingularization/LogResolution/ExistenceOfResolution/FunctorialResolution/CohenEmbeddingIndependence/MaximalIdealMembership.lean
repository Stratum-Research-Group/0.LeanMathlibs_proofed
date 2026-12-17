import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CohenEmbeddingIndependence.Defs
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CohenEmbeddingIndependence.MaximalIdealMembership
open IsLocalRing

section

section

variable {R Oy : Type*} [CommRing R] [IsLocalRing R] [CommRing Oy] [IsDomain Oy] [IsLocalRing Oy]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CohenEmbeddingIndependence.mem_maximalIdeal_of_map_mem (ev : R →+* Oy) [IsLocalHom ev] {a : R} (h : ev a ∈ maximalIdeal Oy) : a ∈ maximalIdeal R := by
  by_contra h'
  exact (notMem_maximalIdeal.2 ((notMem_maximalIdeal.1 h').map ev)) h

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CohenEmbeddingIndependence.MaximalIdealMembership
