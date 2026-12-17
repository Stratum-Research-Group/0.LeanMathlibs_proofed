import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.AmbientFieldLargeResidue
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.ImageDirection
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionTransfer.ImageDirections
universe u
theorem imageOfDirectionIsDirectionWithAffineCenter (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] : ExistsImageCoordinateTranslationWithAffineCenter k := by
  intro K _ _ Ω _ _ _ η P L σ l α cap hP hL hax h0 h1
  exact ⟨imageDirection hP hL σ l α hax cap h0 h1, exists_isAffineModel_imageSubalgebra_eq_centerLocalization hP hL σ, rfl, isImageDirection_transportAlgHom P L hL α,
    fun t _ => isNormNonincreasingOnDisc_imageDirection_iff hP hL σ l α hax cap h0 h1 t⟩
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionTransfer.ImageDirections
