import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.IdentityPrincipleProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.JacobianBallPoint
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.PowerSeriesLiftAndJacobian
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Localization.FractionRing
namespace Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.PowerSeriesLiftAndJacobianSupplement
section

open NNReal

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ProdRadiusLeNormJacDet (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (n : ℕ) : Prop :=
  ∀ (π₀ : O) (ρ : Fin n → O) (h : MvPowerSeries (Fin n) (WittVector p O))
    (E Θ : Fin n → MvPowerSeries (Fin n) (WittVector p O)),
    V.v π₀ < 1 →
    (∀ i, MvPowerSeries.constantCoeff (E i) = 0) → (∀ k, MvPowerSeries.constantCoeff (Θ k) = 0) →
    (∀ i, MvPowerSeries.subst Θ (E i) -
        algebraMap (WittVector p O) _ (WittVector.teichmuller p (ρ i)) * MvPowerSeries.X i ∈
      Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller ρ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)}) →
    ∏ i, V.v (ρ i) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (MvPowerSeries.constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.jacobianDet E)

end

end Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.PowerSeriesLiftAndJacobianSupplement
