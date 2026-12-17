import Desingularization.LogResolution.UniformizationStates.TwistedDerivation
open MvPowerSeries MvPowerSeries.WithPiTopology

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.ConvergentArcs

section
variable {P : Type u} [Field P] {n : ℕ}

theorem finite_support_coeff_taylor_term (x : (Fin n →₀ ℕ) → PowerSeries P) (δ : Fin n → PowerSeries P)
    (hδ : ∀ i, PowerSeries.constantCoeff (δ i) = 0) (m : ℕ) :
    (Function.support fun d : Fin n →₀ ℕ =>
      PowerSeries.coeff m (x d * d.prod fun i e => δ i ^ e)).Finite := by
  letI : UniformSpace P := ⊥
  haveI : DiscreteUniformity P := ⟨rfl⟩
  haveI : DiscreteTopology P := ⟨rfl⟩
  let δ' : Fin n → MvPowerSeries Unit P := δ
  have hE : HasEval δ' := ⟨fun i => isTopologicallyNilpotent_of_constantCoeff_zero (hδ i), by simp⟩
  let F : MvPowerSeries (Fin n) (MvPowerSeries Unit P) := x
  have h1 := (hasSum_aeval hE F).map (coeff (Finsupp.single () m)) (continuous_coeff P _)
  exact Summable.hasFiniteSupport_of_discreteTopology _ h1.summable

end
end Desingularization.LogResolution.AlgClosedValuedFields.ConvergentArcs
