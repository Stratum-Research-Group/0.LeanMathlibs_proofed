import Desingularization.LogResolution.PresentationChains.PresentationFamilies
import Desingularization.LogResolution.LocalPrincipalization.SncPrincipalization

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas

def prodChart {k Kb K : Type u} [Field k] [Field Kb] [Algebra k Kb] [Field K] [Algebra k K] {N : ℕ}
    (ι : Kb →ₐ[k] K) (β : Fin N → K) (A : Subalgebra k Kb) (h : K) : Subalgebra k K :=
  Algebra.adjoin k ((ι '' (A : Set Kb)) ∪ Set.range β ∪ {h⁻¹})

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
