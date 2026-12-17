import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.QuasiProjectivityStability
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc

universe u

def specializationImage {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
    (η : Subalgebra k K) (ρ : η →ₐ[k] K') (R : Subalgebra k K) : Subalgebra k K' :=
  Subalgebra.map ρ (Subalgebra.comap η.val R)

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
