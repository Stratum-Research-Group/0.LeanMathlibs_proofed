import Desingularization.LogResolution.ThickLocalUniformization.LocalUniformizationThick
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.PthPowerCoefficients
universe u

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties

theorem isThick_of_components {K : Type u} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (v : Valuation K NNReal) {D : ℕ} (t : Fin D → K)
    (ht : ∀ f : K, ∃! a : (Fin D → Fin p) → K, f = ∑ I, (∏ i, t i ^ (I i : ℕ)) * a I ^ p)
    (C : NNReal) (hC : 0 < C)
    (hbd : ∀ (a : (Fin D → Fin p) → K) (I : Fin D → Fin p),
      C * v (a I) ^ p ≤ v (∑ J, (∏ i, t i ^ (J i : ℕ)) * a J ^ p)) : Desingularization.LogResolution.ThickLocalUniformization.IsThick p v :=
  PthPowerCoefficients.hasBoundedPthPowerCoefficients_of_components p v t ht C hC hbd

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties
