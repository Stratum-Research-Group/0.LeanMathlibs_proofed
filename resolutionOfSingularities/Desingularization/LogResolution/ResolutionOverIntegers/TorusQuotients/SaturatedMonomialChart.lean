import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.AwayToricChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SaturatedMonomialChart

def saturation {n l : ℕ} (M0 : AddSubmonoid ((Fin n → ℤ) × (Fin l → ℤ))) : Set ((Fin n → ℤ) × (Fin l → ℤ)) :=
  {q | ∃ m : ℕ, 0 < m ∧ m • q ∈ M0}

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SaturatedMonomialChart
