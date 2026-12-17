import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.GradedExpansionOfNaturalCover
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.MonomialBaseRigidity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase IsBase)
open Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators (IsIntegrallyClosedIn)
universe u

theorem hasGradedLocalExpansionData_of_naturalChartsCover (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) (hB : FrobeniusLiftBase Λ p κ red s t φ)
    (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K']
    [Algebra K K'] [IsScalarTower Λ K K'] (F₀ : InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) {l : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K')
    (V : PointSpace Λ K') (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O) (hN : 1 ≤ N)
    (hAC : MonicPolynomialsHaveRoots Vp) (hBoundedSeminormsArePullbacks : BoundedSeminormsArePullbacks Vp κ) (hNaturalChartsCoverBoundary : NaturalChartsCoverBoundary p F₀ N X' V) (hRC : IsRigidOnNaturalChartsOfMonomialBase p F₀ N X' V Vp) :
    HasGradedLocalExpansionDataOnBoundary p F₀ N X' V Vp := by
  intro r' R hR h1
  obtain ⟨D, hmono, hxs⟩ := hNaturalChartsCoverBoundary R hR h1
  obtain ⟨DT, -⟩ := existsGradedExpansionDataOfKerLe Λ K K' p κ red t F₀ N X' V O Vp ⟨inferInstance, inferInstance, e, s, φ, hB⟩ hN hAC hBoundedSeminormsArePullbacks R D
    hmono hxs (hRC R D hmono) (kerLeKerReduction_of_isDomain_quotient hB F₀ X' D.c D.dom) r'
  exact ⟨DT⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading
