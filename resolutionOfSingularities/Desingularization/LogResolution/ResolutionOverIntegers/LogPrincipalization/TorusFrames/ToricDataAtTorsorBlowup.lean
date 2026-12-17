import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.LaurentMonomialCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
universe u

namespace ToricMonomialAlgebra

def adjoinInv {Λ K₂ : Type u} [CommRing Λ] [Field K₂] [Algebra Λ K₂] (B : Subalgebra Λ K₂) (d : K₂) :
    Subalgebra Λ K₂ :=
  Algebra.adjoin Λ ((B : Set K₂) ∪ {d⁻¹})

end ToricMonomialAlgebra

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
