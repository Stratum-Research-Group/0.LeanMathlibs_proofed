import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltPointOfCoords
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdealNormDescentAlongLocalProduct
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift
universe u

variable {Λ K Kh : Type u} [CommRing Λ] [Field K] [Field Kh] [Algebra Λ K] [Algebra Λ Kh] [Algebra K Kh]
  [IsScalarTower Λ K Kh]
variable (A : Subalgebra Λ K) {n : ℕ} (z : Fin n → Kh)

theorem mvPolynomialEvalCoords_C (a : A) : mvPolynomialEvalCoords A z (MvPolynomial.C a) = algebraMap K Kh a := by
  show (MvPolynomial.eval₂Hom (chartAlgebraMap A) z) (MvPolynomial.C a) = _
  rw [MvPolynomial.eval₂Hom_C]; rfl

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdealNormDescentAlongLocalProduct
