import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.TorsorBlowupChartPairs
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.RadiusTorsorProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.ChartLiftsOfUntilts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ClosedRadiusBall
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ChartMonomialFactorization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.StrictChartExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.LogLiftContraction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.SeparatedBallLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.ModelSeparation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.CubeTowerBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction
universe u

namespace BallShrinking

section
variable {k K : Type u} [CommRing k] [IsLocalRing k] [Field K] [Algebra k K]
variable {mm : ℕ} {tt : Fin mm → k}
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ} {eb : ℕ} {sb : Fin eb → k} {φb : k →+* k}
variable (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F) (i : ℕ)

theorem restrictionShrinksBalls_of_frobeniusLiftBase [FaithfulSMul k K] (hBR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red sb tt φb) (hExistsLiftNearBall : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SeparatedLiftNearBall.ExistsLiftNearOfMemBallOfSeparated k)
    (hC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.TorsorBlowupChartPairs.ChartPairOverTorsorBlowupExists V tt T i) (hMo : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.TorsorBlowupChartPairs.CubeVariableAndTorsorMonomial V tt T i) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.RestrictionShrinksBalls κ V tt T i := by
  intro hG _ r₀ D U Uc m hU hUc hlb htl hY P Q P₁ Q₁ r hP _ hr1 hrP hrQ hin
  have hac : MonicPolynomialsHaveRoots V := hG.1
  have hcy : UntiltFieldIsValued V := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V
  have : FaithfulSMul k D.K₂ := (faithfulSMul_iff_algebraMap_injective k D.K₂).2 (by
    rw [IsScalarTower.algebraMap_eq k K D.K₂]
    exact (algebraMap K D.K₂).injective.comp (FaithfulSMul.algebraMap_injective k K))
  have hr1' : r.toNNReal ≤ 1 := Real.toNNReal_le_one.mpr hr1
  obtain ⟨c', jP', jQ', τP', τQ', hLP', hLQ', hsc', hd'⟩ := id hin
  rw [if_pos rfl] at hd'
  have hUD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.InUnitBall (boundaryIdeal D) (normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.radiusTorsor (T.X' (i+2)).F Uc r₀ D.Tt) m) P Q :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.inUnitBall_of_chartDistance_lt_one hBR (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.monomialEqProdChartCoordMulUnit k p κ red sb tt φb
      (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDistanceBallPoints.logCoordIsUnitOrPrime k)) hac c' hLP' hLQ' hsc' (lt_of_lt_of_le hd' hr1')
  obtain ⟨R, hR, hsgc, -, hmono⟩ := hUD
  obtain ⟨hlam, hT⟩ := hMo r₀ D U Uc m hU hUc hlb htl hY R hR
  obtain ⟨b₁, hb₁, hP1, hQ1⟩ := hmono _ hlam (hsgc.1.1 hlam.1) (hsgc.2.1.1 hlam.1)
  obtain ⟨b₂, hb₂, hP2, hQ2⟩ := hmono _ hT (hsgc.1.1 hT.1) (hsgc.2.1.1 hT.1)
  refine ⟨?_, ⟨b₁, hb₁, ⟨_, by exact_mod_cast hP1⟩, ⟨_, by exact_mod_cast hQ1⟩⟩,
    ⟨b₂, hb₂, ⟨_, by exact_mod_cast hP2⟩, ⟨_, by exact_mod_cast hQ2⟩⟩⟩
  obtain ⟨c, c'', L, jP, τP, hA, hσ, hLP''⟩ := hC hac hcy r₀ D U Uc m hU hUc hlb htl hY P hP c' jP' τP' hLP'
  obtain ⟨W, hW, hYW⟩ := hY.1
  have hsep : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SeparatedSpaceBall.IsSeparatedSpace (normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.radiusTorsor (T.X' (i+2)).F Uc r₀ D.Tt) m) :=
    fun R₁ h₁ R₂ h₂ O' hO d₁ d₂ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.modelsSeparated k D.K₂ _ D.X2.F W hW R₁ (hYW.1 h₁) R₂ (hYW.1 h₂) O' hO d₁ d₂
  obtain ⟨jQ, τQ, hLQ'', hSC, hd⟩ := hExistsLiftNearBall D.K₂ D.K₂ p O V hac hcy (boundaryIdeal D) _ hsep
    (AlgHom.id k D.K₂) c'' P Q jP τP r.toNNReal true hLP'' hr1' (by simp) hin
  rw [if_pos rfl] at hd
  have hd1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V c''.C jP jQ < 1 := lt_of_lt_of_le hd hr1'
  obtain ⟨hSCc, hdc⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.logLiftContractsDistance V c.n c''.n c.S c''.S hac c.C c''.C L jP jQ τP τQ
    hLP''.2.1 hLQ''.2.1 hSC hd1
  obtain ⟨τ1, h1⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.BallShrinking.exists_isChartLift_comp_logLift (restrictionHom D) c c'' L hA hσ hLP''
  obtain ⟨τ2, h2⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.BallShrinking.exists_isChartLift_comp_logLift (restrictionHom D) c c'' L hA hσ hLQ''
  refine ⟨c, jP.comp L.Φ, jQ.comp L.Φ, τ1, τ2, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.BallShrinking.isChartLift_of_untiltRestrictsTo (restrictionHom D) c h1 hrP,
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.BallShrinking.isChartLift_of_untiltRestrictsTo (restrictionHom D) c h2 hrQ, hSCc, ?_⟩
  rw [if_pos rfl]
  exact lt_of_le_of_lt hdc hd

end
end BallShrinking
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution
