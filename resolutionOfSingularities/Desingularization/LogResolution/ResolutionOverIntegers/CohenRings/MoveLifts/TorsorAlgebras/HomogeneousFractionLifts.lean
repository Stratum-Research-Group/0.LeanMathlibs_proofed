import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.EvaluationModUniformizer
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.HomogeneousFractionLifts
open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas  

open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood   Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.HomogeneousFractionLifts.existsHomogeneousFractionLifts : ExistsHomogeneousFractionLifts.{u} := by
  intro Rb _ πb E _ N1 nB M W _ pc wβ wθ τ H₁ sb th h
  choose k P hW hP using h
  have hu : IsUnit (algebraMap (MvPolynomial (Fin N1) Rb) (Localization.Away H₁) H₁) :=
    IsLocalization.Away.algebraMap_isUnit H₁
  refine ⟨fun m => IsLocalization.mk' (Localization.Away H₁) (P m)
    (⟨H₁ ^ k m, ⟨k m, rfl⟩⟩ : Submonoid.powers H₁), fun m => ?_⟩
  have hs : IsLocalization.mk' (Localization.Away H₁) (P m)
      (⟨H₁ ^ k m, ⟨k m, rfl⟩⟩ : Submonoid.powers H₁) *
      algebraMap _ _ H₁ ^ k m = algebraMap _ _ (P m) := by
    have := IsLocalization.mk'_spec (Localization.Away H₁) (P m)
      (⟨H₁ ^ k m, ⟨k m, rfl⟩⟩ : Submonoid.powers H₁)
    simpa [map_pow] using this
  refine ⟨?_, k m, P m, hW m, hs⟩
  have hu' : IsUnit ((Ideal.Quotient.mk (Ideal.span {(algebraMap (MvPolynomial (Fin N1) Rb)
      (Localization.Away H₁) (MvPolynomial.C πb))})) (algebraMap _ _ H₁) ^ k m) :=
    (hu.map _).pow _
  apply hu'.mul_right_cancel
  rw [hP m, ← hs, map_mul, map_pow]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.HomogeneousFractionLifts
