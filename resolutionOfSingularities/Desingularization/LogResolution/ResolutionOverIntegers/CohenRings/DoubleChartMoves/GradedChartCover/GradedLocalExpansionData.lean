import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.NaturalChartRigidity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.GradedExpansionOfWindow
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.LinkedChartFamilyOfMonoRigid
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def NaturalChartsCoverOfStandardHyp : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K']
    [Algebra K K'] [IsScalarTower Λ K K'] (F₀ : InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) {l : ℕ} (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K')
    (V : PointSpace Λ K') (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O),
    StandardPointConstructionHyp Λ p κ K K' F₀ N X' V O Vp → NaturalChartsCoverBoundaryWithWeightZero p F₀ N X' V

theorem gradedLocalExpansionDataExists_of_naturalChartsCover (hNat : NaturalChartsCoverOfStandardHyp Λ p κ red s t φ) : GradedLocalExpansionDataExistsOfWindow Λ p κ red s t φ := by
  intro hB K K' _ _ _ _ _ _ _ _ F₀ N l X' O _ _ _ Vp hPrem _ _ hAC V T r₀ hW
  have hS : StandardPointConstructionHyp Λ p κ K K' F₀ N X' V O Vp :=
    ⟨(hPrem.2.1 N rfl).1, hAC, ⟨hW.2.1, hW.2.2.1, hW.2.2.2.1, hW.1⟩, hPrem.2.1 N rfl, hPrem.2.2.1, hPrem.2.2.2.1⟩
  exact ChartFractions.BallPointReading.hasGradedLocalExpansionData_of_naturalChartsCover Λ p κ red s t φ hB K K' F₀ N X' V O Vp hS.1 hAC hPrem.2.2.1
    (fun R hR h1 => by obtain ⟨D, h2, h3, -⟩ := hNat hB K K' F₀ N X' V O Vp hS R hR h1; exact ⟨D, h2, h3⟩)
    (ChartFractions.BallPointReading.isRigidOnNaturalChartsOfMonomialBase Λ p κ red s t φ hB K K' F₀ N X' V O Vp hS)
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
