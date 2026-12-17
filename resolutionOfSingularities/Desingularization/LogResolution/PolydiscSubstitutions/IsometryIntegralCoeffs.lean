import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.PolydiscSubstitutions.LiftToFiber
import Desingularization.LogResolution.AdditivePolynomials.ValuedFieldEmbedding
import Desingularization.LogResolution.UniformizationStates.ArcsOfLargeResidueField
import Desingularization.LogResolution.PurelyInseparableApproximation.OrthonormalFlagBasis
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.IsometricHull
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations

section
variable {k : Type u} [Field k] {p : ℕ}

lemma norm_symm_apply_of_isometry {Q Q' : Type u} [NormedField Q] [NormedField Q'] [Algebra k Q] [Algebra k Q']
    (e : Q ≃ₐ[k] Q') (he : ∀ x, ‖e x‖ = ‖x‖) (x : Q') : ‖e.symm x‖ = ‖x‖ := by
  have h := he (e.symm x)
  rw [AlgEquiv.apply_symm_apply] at h
  exact h.symm

lemma hasIntegralCoeffs_map_and_constantCoeff_map {Q Q' : Type u} [NormedField Q] [NormedField Q'] {m : ℕ} (f : Q →+* Q')
    (hf : ∀ x, ‖f x‖ = ‖x‖) {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q} (hg : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g ∧ constantCoeff g = 0) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (map f g) ∧ constantCoeff (map f g) = 0 :=
  ⟨fun I => by rw [coeff_map, hf]; exact hg.1 I, by simp [hg.2]⟩

end

end Desingularization.LogResolution.ArtinSchreierFlows.IsometricHull
