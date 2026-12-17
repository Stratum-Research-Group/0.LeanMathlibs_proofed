import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.NormalizedBlowupNoetherianConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

def BoundaryMonomialDescendsAlongPolynomialLocalization : Prop := ∀ (Λ K K' : Type u) [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K']
  (ι : K →ₐ[Λ] K') (R : Subalgebra Λ K) (R' : Subalgebra Λ K') {N : ℕ} (z : Fin N → K')
  (Q : Ideal (Algebra.adjoin Λ (ι '' (R : Set K) ∪ Set.range z))) (π : IdealSheaf Λ K) (π' : IdealSheaf Λ K'),
  IsNoetherianRing R → IsLocalRing R → AlgebraicIndependent ι.toRingHom.fieldRange z → Q.IsPrime →
  R' = localizationAt (Algebra.adjoin Λ (ι '' (R : Set K) ∪ Set.range z)) Q → R'.comap ι = R →
  π R ⊆ R → π R = spanIn R (π R) → π' R' = spanIn R' (ι '' π R) → IsStrictNormalCrossingsPrincipal π R →
  ∀ m ∈ boundaryMonoid π' R', ∃ u, IsUnitIn R' u ∧ ∃ m₀ ∈ boundaryMonoid π R, m = u * ι m₀

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization
