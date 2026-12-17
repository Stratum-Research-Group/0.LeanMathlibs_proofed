import Desingularization.LogResolution.AdditivePolynomials.IsometriesPermuteFibers
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

variable (k : Type u) [Field k] (p : ℕ)

def TaylorProperties (κ : QuotientKind) : Prop := ForallDescentLevel k p κ fun {_ P _ _ _ _ _ _ _ η n _ j _} _ _ Y =>
  (∀ (h : Y.S.M) (x : Y.KKj), (x : P) = η h → Y.tayj x = Y.S.Φ h) ∧ (∀ h : Y.S.M, η h ∈ Y.KKj) ∧
  ∀ x : Y.KKj, (x : P) ∈ Y.Kj → Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} (Y.tayj x)

def WholeLevelProperties : Prop := ForallDescentLevel k p .top fun _ _ Y => Y.Kj = Y.T.K' ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism Y.w₀ ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism Y.w

end Desingularization.LogResolution.AnalyticFrames
