import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.ZeroSectionNeighborhoods.ZeroSectionNeighborhoodMap
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames

namespace ZeroSectionNeighborhood

open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood

section
variable {E : Type u} [CommRing E] {n n' : ℕ}

noncomputable def awayRenameEquiv (e : Fin n ≃ Fin n') (h : MvPolynomial (Fin n) E) :
    Localization.Away h ≃+* Localization.Away (MvPolynomial.rename e h) :=
  IsLocalization.ringEquivOfRingEquiv (M := Submonoid.powers h)
    (T := Submonoid.powers (MvPolynomial.rename e h)) (Localization.Away h)
    (Localization.Away (MvPolynomial.rename e h)) (MvPolynomial.renameEquiv E e).toRingEquiv
    (by rw [Submonoid.map_powers]; rfl)

noncomputable def renameZeroSectionNbhdMap (τ : ZeroSectionNbhdMap E n) (e : Fin n ≃ Fin n') : ZeroSectionNbhdMap E n' where
  h := MvPolynomial.rename e τ.h
  h0 := by rw [MvPolynomial.constantCoeff_rename, τ.h0]
  tau := (awayRenameEquiv e τ.h).toRingHom.comp τ.tau

end

end ZeroSectionNeighborhood

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames
