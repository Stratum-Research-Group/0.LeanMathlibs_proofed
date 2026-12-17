import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.CoordinateEvaluation
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.HomogeneousPolynomialFrame

variable {N j : ℕ}

def monomialWeight (w : Fin N → Fin j → ℤ) (d : Fin N →₀ ℕ) : Fin j → ℤ := ∑ b, d b • w b

@[simp] theorem monomialWeight_zero (w : Fin N → Fin j → ℤ) : monomialWeight w 0 = 0 := by simp [monomialWeight]

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.HomogeneousPolynomialFrame
