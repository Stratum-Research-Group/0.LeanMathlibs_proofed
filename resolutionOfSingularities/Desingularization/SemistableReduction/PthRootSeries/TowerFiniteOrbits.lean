import Desingularization.SemistableReduction.PthRootSeries.ArtinSchreierTowerDefinitions
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs Desingularization.SemistableReduction.AffinoidFrames
variable (k : Type u) [Field k] (p : ℕ)

def TowerFiniteOrbitsOfPos : Prop :=
  ∀ (j : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P] [Algebra k P] (β β' w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (r : ℕ),
    0 < j → Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P → IsArtinSchreierTower p r w → (∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β' m) ∧ β m = subst w (β' m)) → Desingularization.NonarchimedeanAnalysis.Polydisc.IsHomogeneousEverywhere k β ∅ →
    (∀ a a' : Fin j → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' → (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (β' m) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (β' m)) → a = a') →
    ∃ T : ArtinSchreierTower j P, T.levelCoords p T.r = w ∧ T.FiniteOrbits p β

end Desingularization.SemistableReduction.ArtinSchreierDiscs
