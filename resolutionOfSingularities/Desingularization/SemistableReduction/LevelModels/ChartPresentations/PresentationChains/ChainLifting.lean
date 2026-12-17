import Desingularization.SemistableReduction.GlobalPresentations.LogBlowupsAndTaylorIdeals
import Desingularization.SemistableReduction.GlobalPresentations.StablePresentations
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChartFamily
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BlowupFamilies.PresentationChain
open Desingularization.SemistableReduction Desingularization
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u
variable (k : Type u) [Field k]

def StableIntegralClosureAndExtension : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) W V
    (c : PresentationChain F V), F.IsNormalizedBlowupModel W → Desingularization.LogRegularModels.IsOpenSubspace V W → F.G.IsCoveredByInvariantCharts V →
  (∀ J, c.IsStable V J → c.IsStable V (fun R => Desingularization.LogRegularModels.integralClosureIdeal R (J R)) ∧
    ∀ m ∈ c.M, m.IsStrictlyStable V (fun R => Desingularization.LogRegularModels.integralClosureIdeal R (J R))) ∧
  (∀ V' J, Desingularization.LogRegularModels.IsOpenSubspace V' V → V'.Nonempty → F.G.IsCoveredByInvariantCharts V' → F.IsAdmissibleIdeal V' J →
    (∀ m ∈ c.M, m.IsStrictlyStable V' J) → ∀ m ∈ c.M, m.IsStrictlyStable V (Desingularization.LogRegularModels.extendByClosure V' J))

def ChainLiftsToNormalizedBlowup : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) W V
    (c : PresentationChain F V) J, F.IsNormalizedBlowupModel W → Desingularization.LogRegularModels.IsOpenSubspace V W → F.G.IsCoveredByInvariantCharts V → c.IsStable V J →
  ∃ c' : PresentationChain F (Desingularization.LogRegularModels.normalizedBlowup V J), c'.tor = c.tor ∧
    List.Forall₂ (fun (m : ChartFamily V) (m' : ChartFamily (Desingularization.LogRegularModels.normalizedBlowup V J)) =>
      ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup V J, m'.presAt R ⊆ m.presAt R) c.M c'.M

end Desingularization.SemistableReduction.BlowupFamilies.PresentationChain
