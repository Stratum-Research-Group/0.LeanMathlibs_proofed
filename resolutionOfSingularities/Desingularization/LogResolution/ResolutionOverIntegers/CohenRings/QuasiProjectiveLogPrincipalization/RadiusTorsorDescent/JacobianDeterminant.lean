import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.DistinguishedBallCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.BlowupChartRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.JacobianDeterminantNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.JacobianDeterminant
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart MvPowerSeries
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem jacobianDet_rfl {n : ℕ} (E : Fin n → MvPowerSeries (Fin n) (WittVector p O)) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization.jacobianDet rfl E = jacobianDet E := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization.jacobianDet jacobianDet
  simp only [Fin.cast_eq_self]

theorem jacobianDet_subst {n₁ n₂ n₃ : ℕ} (h₁ : n₁ = n₂) (h₂ : n₂ = n₃)
    (E₁ : Fin n₁ → MvPowerSeries (Fin n₂) (WittVector p O))
    (E₂ : Fin n₂ → MvPowerSeries (Fin n₃) (WittVector p O)) (hE₁ : ∀ i, constantCoeff (E₁ i) = 0)
    (hE₂ : ∀ l, constantCoeff (E₂ l) = 0) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization.jacobianDet (h₁.trans h₂) (fun i => subst E₂ (E₁ i)) =
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization.jacobianDet h₁ E₁ * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization.jacobianDet h₂ E₂ := by
  subst h₁ h₂
  show Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization.jacobianDet rfl _ = _
  rw [jacobianDet_rfl, jacobianDet_rfl, jacobianDet_rfl]
  exact Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.jacDetSubstEqMul _ E₁ E₂ hE₁ hE₂

theorem valuation_pow_le_untiltNorm_jacobianDet (V : PerfectCompleteValuation p O) {n n' : ℕ} (h : n = n') (π₀ ρ : O) (hh : MvPowerSeries (Fin n) (WittVector p O))
    (E : Fin n → MvPowerSeries (Fin n') (WittVector p O)) (Θ : Fin n' → MvPowerSeries (Fin n) (WittVector p O))
    (hπ : V.v π₀ < 1) (hρ : ρ ≠ 0) (hE : ∀ i, constantCoeff (E i) = 0) (hΘ : ∀ k, constantCoeff (Θ k) = 0)
    (hs : ∀ i, subst Θ (E i) - algebraMap (WittVector p O) _ (WittVector.teichmuller p ρ) * X i ∈
      Ideal.span {rescaleByTeichmuller ρ (distinguishedPowerSeries π₀ hh)}) :
    V.v ρ ^ n ≤ untiltNorm V (constantCoeff (distinguishedPowerSeries π₀ hh)) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization.jacobianDet h E) := by
  subst h
  rw [jacobianDet_rfl]
  exact Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.radiusPowLeJacobianNorm V _ π₀ ρ hh E Θ hπ hρ (V.le_one ρ) hE hΘ hs

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.JacobianDeterminant
