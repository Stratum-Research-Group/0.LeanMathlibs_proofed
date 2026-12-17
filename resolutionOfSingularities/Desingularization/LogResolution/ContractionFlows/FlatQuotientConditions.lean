import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.ContractionFlows.ArtinSchreierTowerOrbits
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations
variable (k : Type u) [Field k] (p : ℕ)

def QuotientSurjectiveFiniteFibers : Prop :=
  ∀ (j : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P] [Algebra k P] (w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P),
    Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P → Desingularization.NonarchimedeanAnalysis.Polydisc.IsQuotientPolydisc p w → (∀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g → Desingularization.NonarchimedeanAnalysis.supNorm (subst w g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = Desingularization.NonarchimedeanAnalysis.supNorm g) ∧
    ∀ z : Fin j → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z → (∃ a, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (w m) = z m) ∧
      {a | InOpenUnitPolydisc a ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (w m) = z m}.Finite

def QuotientStableUnderBaseChange : Prop :=
  ∀ (j : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P] [Algebra k P] (w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    (E : BigIsometricExtension k P), Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P → Desingularization.NonarchimedeanAnalysis.Polydisc.IsQuotientPolydisc p w → Desingularization.NonarchimedeanAnalysis.Polydisc.IsQuotientPolydisc p fun m => map (E.i : P →+* E.Q) (w m)

end Desingularization.LogResolution.ArtinSchreierFlows
