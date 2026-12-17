import Desingularization.LogResolution.ContractionFlows.ArtinSchreierTowerOrbits
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations
variable (k : Type u) [Field k] (p : ℕ)

def ExistsTowerFiniteOrbitsOfPos : Prop :=
  ∀ (j : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P] [Algebra k P] (β β' w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (r : ℕ),
    0 < j → Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P → IsArtinSchreierTower p r w → (∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β' m) ∧ β m = subst w (β' m)) → Desingularization.NonarchimedeanAnalysis.Polydisc.IsHomogeneousEverywhere k β ∅ →
    (∀ a a' : Fin j → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' → (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (β' m) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (β' m)) → a = a') →
    ∃ T : ArtinSchreierTower j P, T.levelCoords p T.r = w ∧ T.HasFiniteOrbits p β

end Desingularization.LogResolution.ArtinSchreierFlows
