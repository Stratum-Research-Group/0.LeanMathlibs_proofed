import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.WittVectorDVR.WittVectorBase
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase

namespace DVRResidueMap

variable {Λ : Type u} [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ] {p : ℕ} [Fact p.Prime]
  {kb : Type u} [Field kb] [CharP kb p] [PerfectRing kb p] {toW : Λ →+* WittVector p kb}

noncomputable def residueRingHom (toW : Λ →+* WittVector p kb) : Λ →+* kb := WittVector.constantCoeff.comp toW

theorem residueRingHom_apply (x : Λ) : residueRingHom toW x = (toW x).coeff 0 := rfl

end DVRResidueMap

end Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase
