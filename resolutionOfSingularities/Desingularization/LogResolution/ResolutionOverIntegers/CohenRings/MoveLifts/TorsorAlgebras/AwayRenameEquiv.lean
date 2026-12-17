import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.ZeroSectionNeighborhoods.ZeroSectionNeighborhoodMap
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.ZeroSectionNeighborhoods.RenameZeroSectionMap
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

namespace ChartAtlas

open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood

section
variable {E : Type u} [CommRing E] {n n' : ℕ}

export Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.ZeroSectionNeighborhood (awayRenameEquiv renameZeroSectionNbhdMap)

theorem awayRenameEquiv_algebraMap (e : Fin n ≃ Fin n') (h : MvPolynomial (Fin n) E) (x : MvPolynomial (Fin n) E) :
    Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.ZeroSectionNeighborhood.awayRenameEquiv e h (algebraMap _ _ x) = algebraMap _ _ (MvPolynomial.rename e x) :=
  IsLocalization.ringEquivOfRingEquiv_eq _ x

theorem awayRenameEquiv_baseMap (τ : ZeroSectionNbhdMap E n) (e : Fin n ≃ Fin n') (x : E) :
    Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.ZeroSectionNeighborhood.awayRenameEquiv e τ.h (τ.baseMap x) = (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.ZeroSectionNeighborhood.renameZeroSectionNbhdMap τ e).baseMap x := by
  change Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.ZeroSectionNeighborhood.awayRenameEquiv e τ.h (algebraMap (MvPolynomial (Fin n) E) (Localization.Away τ.h) (MvPolynomial.C x)) =
    algebraMap (MvPolynomial (Fin n') E) (Localization.Away (MvPolynomial.rename e τ.h)) (MvPolynomial.C x)
  rw [awayRenameEquiv_algebraMap, MvPolynomial.rename_C]

theorem awayRenameEquiv_comp_baseMap (τ : ZeroSectionNbhdMap E n) (e : Fin n ≃ Fin n') :
    (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.ZeroSectionNeighborhood.awayRenameEquiv e τ.h).toRingHom.comp τ.baseMap = (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.ZeroSectionNeighborhood.renameZeroSectionNbhdMap τ e).baseMap :=
  RingHom.ext fun x => awayRenameEquiv_baseMap τ e x

theorem awayRenameEquiv_fiberCoord (τ : ZeroSectionNbhdMap E n) (e : Fin n ≃ Fin n') (c : Fin n) :
    Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.ZeroSectionNeighborhood.awayRenameEquiv e τ.h (τ.fiberCoord c) = (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.ZeroSectionNeighborhood.renameZeroSectionNbhdMap τ e).fiberCoord (e c) := by
  change Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.ZeroSectionNeighborhood.awayRenameEquiv e τ.h (algebraMap (MvPolynomial (Fin n) E) (Localization.Away τ.h) (MvPolynomial.X c)) =
    algebraMap (MvPolynomial (Fin n') E) (Localization.Away (MvPolynomial.rename e τ.h)) (MvPolynomial.X (e c))
  rw [awayRenameEquiv_algebraMap, MvPolynomial.rename_X]

theorem awayRenameEquiv_symm_baseMap (τ : ZeroSectionNbhdMap E n) (e : Fin n ≃ Fin n') (x : E) :
    (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.ZeroSectionNeighborhood.awayRenameEquiv e τ.h).symm ((Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.ZeroSectionNeighborhood.renameZeroSectionNbhdMap τ e).baseMap x) = τ.baseMap x := by
  rw [← awayRenameEquiv_comp_baseMap]
  exact RingEquiv.symm_apply_apply _ _

theorem awayRenameEquiv_symm_fiberCoord (τ : ZeroSectionNbhdMap E n) (e : Fin n ≃ Fin n') (c : Fin n') :
    (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.ZeroSectionNeighborhood.awayRenameEquiv e τ.h).symm ((Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.ZeroSectionNeighborhood.renameZeroSectionNbhdMap τ e).fiberCoord c) = τ.fiberCoord (e.symm c) := by
  rw [← Equiv.apply_symm_apply e c, ← awayRenameEquiv_fiberCoord, Equiv.symm_apply_apply]
  exact RingEquiv.symm_apply_apply _ _

theorem isIdentityOnZeroSection_renameZeroSectionNbhdMap (τ : ZeroSectionNbhdMap E n) (e : Fin n ≃ Fin n') (h : IsIdentityOnZeroSection τ) : IsIdentityOnZeroSection (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.ZeroSectionNeighborhood.renameZeroSectionNbhdMap τ e) := by
  intro ev hev hb
  have h1 := h (ev.comp (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.ZeroSectionNeighborhood.awayRenameEquiv e τ.h).toRingHom)
    (RingHom.ext fun x => by
      change ev (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.ZeroSectionNeighborhood.awayRenameEquiv e τ.h (τ.baseMap x)) = x
      rw [awayRenameEquiv_baseMap]; exact RingHom.congr_fun hev x)
    (fun c => by
      change ev (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.ZeroSectionNeighborhood.awayRenameEquiv e τ.h (τ.fiberCoord c)) = 0
      rw [awayRenameEquiv_fiberCoord]; exact hb _)
  exact RingHom.ext fun x => RingHom.congr_fun h1 x

theorem isAdditiveInFiberCoords_renameZeroSectionNbhdMap (τ : ZeroSectionNbhdMap E n) (e : Fin n ≃ Fin n') (h : IsAdditiveInFiberCoords τ) : IsAdditiveInFiberCoords (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.ZeroSectionNeighborhood.renameZeroSectionNbhdMap τ e) := by
  intro Dr _ e₁ e₂ e₃ h12 h13 hb
  have h1 := h Dr (e₁.comp (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.ZeroSectionNeighborhood.awayRenameEquiv e τ.h).toRingHom) (e₂.comp (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.ZeroSectionNeighborhood.awayRenameEquiv e τ.h).toRingHom)
    (e₃.comp (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.ZeroSectionNeighborhood.awayRenameEquiv e τ.h).toRingHom)
    (RingHom.ext fun x => by
      change e₂ (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.ZeroSectionNeighborhood.awayRenameEquiv e τ.h (τ.baseMap x)) = e₁ (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.ZeroSectionNeighborhood.awayRenameEquiv e τ.h (τ.baseMap x))
      rw [awayRenameEquiv_baseMap]; exact RingHom.congr_fun h12 x)
    (RingHom.ext fun x => by
      change e₃ (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.ZeroSectionNeighborhood.awayRenameEquiv e τ.h (τ.baseMap x)) = e₁ (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.ZeroSectionNeighborhood.awayRenameEquiv e τ.h (τ.tau x))
      rw [awayRenameEquiv_baseMap]; exact RingHom.congr_fun h13 x)
    (fun c => by
      change e₂ (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.ZeroSectionNeighborhood.awayRenameEquiv e τ.h (τ.fiberCoord c)) = e₁ (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.ZeroSectionNeighborhood.awayRenameEquiv e τ.h (τ.fiberCoord c)) + e₃ (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.ZeroSectionNeighborhood.awayRenameEquiv e τ.h (τ.fiberCoord c))
      rw [awayRenameEquiv_fiberCoord]; exact hb _)
  exact RingHom.ext fun x => RingHom.congr_fun h1 x
end

end ChartAtlas

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
