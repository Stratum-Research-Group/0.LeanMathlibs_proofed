import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.IdealNormConstancyOfUniformBall
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.UniformBallGaussNormBound
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ToricResolution.LogChartProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.UnitBallGaussNorm
universe u

theorem seesIffIdealNormConstantAt (kb : Type u) [Field kb] [Desingularization.LogResolution.FFiniteCharPos kb] (hN : ProductPullbackNormAndSncPrincipal.NormalizedBlowupCommutesWithProjection kb) (hC : ProductPullbackNormAndSncPrincipal.PartOfRegularSystemOfParametersAscends kb) :
    TiltNormAgreementIffSeminormEq kb := by
  have hMono := @Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.taylorMap_preserves_monomialDivisors kb _ _
  have hTay := @Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.taylorMap_existsUnique_at_point kb _ _
  exact seesIffIdealNormConstantAt_of_uniformBallBounds kb hN hC (productChartUniformBallOfGeneratorMem_of_ascends kb hC) (uniformBallGaussNormBound_of_taylorMapPreservesMonomialDivisors kb hMono) hTay

theorem seesIffIdealNormConstant_of_forall_field (hN : ∀ (kb : Type u) [Field kb] [Desingularization.LogResolution.FFiniteCharPos kb], ProductPullbackNormAndSncPrincipal.NormalizedBlowupCommutesWithProjection kb)
    (hC : ∀ (kb : Type u) [Field kb] [Desingularization.LogResolution.FFiniteCharPos kb], ProductPullbackNormAndSncPrincipal.PartOfRegularSystemOfParametersAscends kb) : ProductPullbackUnitBallIffDominated.{u} := by
  refine of_forall_fFiniteCharPos ?_
  intro kb _ _
  exact seesIffIdealNormConstantAt kb (hN kb) (hC kb)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.UnitBallGaussNorm
