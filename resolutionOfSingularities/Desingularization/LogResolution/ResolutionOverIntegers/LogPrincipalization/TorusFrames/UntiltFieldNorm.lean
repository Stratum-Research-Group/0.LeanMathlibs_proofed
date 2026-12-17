import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.LaurentMonomialCharts
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.TorusFrameOrderConditions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UntiltNormChartDistance
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverBaseCriteria
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallRadiusBound
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Mathlib.RingTheory.Unramified.Finite
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization NNReal
universe u

namespace UntiltFieldNorm
section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {V : PerfectCompleteValuation p O}

noncomputable def toUntiltField (V : PerfectCompleteValuation p O) (ξ : WittVector p O) : WittVector p O →+* UntiltField V ξ :=
  (algebraMap (UntiltRing V ξ) (UntiltField V ξ)).comp (Ideal.Quotient.mk _)

theorem toUntiltField_apply (ξ x : WittVector p O) :
    toUntiltField V ξ x = algebraMap (UntiltRing V ξ) (UntiltField V ξ) (Ideal.Quotient.mk _ x) := rfl

theorem zpow_mul_pow_toNat_neg {G : Type*} [Group G] (u : G) (a : ℤ) : u ^ a * u ^ (-a).toNat = u ^ a.toNat := by
  have h := Int.toNat_sub_toNat_neg a
  calc u ^ a * u ^ (-a).toNat = u ^ ((a.toNat : ℤ) - ((-a).toNat : ℤ)) * u ^ (-a).toNat := by rw [h]
    _ = u ^ a.toNat := by rw [zpow_sub, zpow_natCast, zpow_natCast, inv_mul_cancel_right]

end
end UntiltFieldNorm
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
