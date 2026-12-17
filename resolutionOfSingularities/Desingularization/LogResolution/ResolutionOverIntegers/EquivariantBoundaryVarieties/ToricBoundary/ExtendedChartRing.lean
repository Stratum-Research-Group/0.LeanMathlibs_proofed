import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ChartMapRestriction
open scoped BigOperators TensorProduct
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnitFace
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {p : ℕ} {A : Subalgebra k K} {r : ℕ}
  {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α : Fin r → ℤ} (T : ToroidalChart p A Q e α)
  {Q' : AddSubmonoid (Fin r → ℤ)} (hQQ' : Q ≤ Q')

def ExtendedChartRing : Type u := baseChangeChartRing (l := 0) (Q' := Q') T (append_zero_mem_of_le hQQ')

noncomputable instance instCommRingExtendedChartRing : CommRing (ExtendedChartRing T hQQ') := baseChangeChartRingCommRing (l := 0) (Q' := Q') T (append_zero_mem_of_le hQQ')

noncomputable instance instAlgebraToricPolynomialRingExtendedChartRing : Algebra (ToricPolynomialRing k Q' T.c) (ExtendedChartRing T hQQ') := baseChangeChartRingAlgebra (l := 0) (Q' := Q') T (append_zero_mem_of_le hQQ')

end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnitFace
