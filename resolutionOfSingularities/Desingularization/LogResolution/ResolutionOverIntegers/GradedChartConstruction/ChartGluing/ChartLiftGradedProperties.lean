import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.ChartTransitions
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas NNReal

universe u

def ExistsHomogeneousDenominator : Prop := ∀ (k K' : Type u) [CommRing k] [Field K'] [Algebra k K'] (l : ℕ) (G : TorusGrading k K' l)
  (A₁ A₂ R : Subalgebra k K'), Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A₂ → G.IsHomogeneous A₁ → G.IsHomogeneous A₂ → R ∈ spec A₁ → R ∈ spec A₂ →
  ∃ (b : K') (w : Fin l → ℤ), b ∈ A₁ ∧ b ∈ G.pc w ∧ IsUnitIn R b ∧ ∀ y ∈ A₂, ∃ a ∈ A₁, ∃ e : ℕ, y * b ^ e = a

end Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates
