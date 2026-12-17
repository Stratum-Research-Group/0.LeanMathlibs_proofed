import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.PointHom
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

variable (k : Type u) [Field k] (p : ℕ)

def chartDatumTaylorExpansion (κ : ExtensionKind) : Prop := ExistsChartDatumEverywhere k p κ fun {_ P _ _ _ _ _ η n _ j _} _ _ Y =>
  (∀ (h : Y.S.M) (x : Y.KKj), (x : P) = η h → Y.tayj x = Y.S.Φ h) ∧ (∀ h : Y.S.M, η h ∈ Y.KKj) ∧
  ∀ x : Y.KKj, (x : P) ∈ Y.Kj → SupportedIn {m : Fin n | (m : ℕ) < j} (Y.tayj x)

def MaximalExtensionProperties : Prop := ExistsChartDatumEverywhere k p .top fun _ _ Y => Y.Kj = Y.T.K' ∧ IsAutomorphism Y.w₀ ∧ IsAutomorphism Y.w

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame
