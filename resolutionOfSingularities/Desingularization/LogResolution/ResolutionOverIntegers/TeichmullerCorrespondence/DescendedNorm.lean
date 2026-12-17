import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.LocalProductDescent
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.BoundedIdeals
open Pointwise
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdealNormDescentAlongLocalProduct
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsIdealOfLocalRootsOfMaxNorm
universe u

section
variable {Λ K Kh : Type u} [CommRing Λ] [Field K] [Field Kh] [Algebra Λ K] [Algebra Λ Kh] [Algebra K Kh]
  [IsScalarTower Λ K Kh]

def preimageSpace (Xh : PointSpace Λ Kh) (O' : PointSpace Λ K) : PointSpace Λ Kh :=
  {R' | R' ∈ Xh ∧ ∃ R ∈ O', Dominates (comapBase R') R}

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdealNormDescentAlongLocalProduct
