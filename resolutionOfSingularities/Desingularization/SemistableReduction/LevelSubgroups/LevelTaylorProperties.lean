import Desingularization.SemistableReduction.LevelSubgroups.FiberPermutationByIsometries
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames

variable (k : Type u) [Field k] (p : ℕ)

def LevelTaylorProperties (κ : DiscQuotientKind) : Prop := ForallLevel k p κ fun {_ P _ _ _ _ _ η n _ j _} _ _ Y =>
  (∀ (h : Y.S.M) (x : Y.KKj), (x : P) = η h → Y.tayj x = Y.S.Φ h) ∧ (∀ h : Y.S.M, η h ∈ Y.KKj) ∧
  ∀ x : Y.KKj, (x : P) ∈ Y.Kj → Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} (Y.tayj x)

def FullLevelProperties : Prop := ForallLevel k p .top fun _ _ Y => Y.Kj = Y.T.K' ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism Y.w₀ ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism Y.w

end Desingularization.SemistableReduction.AnalyticFrames
