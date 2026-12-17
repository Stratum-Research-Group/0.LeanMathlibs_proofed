import Desingularization.LogResolution.FFiniteResolution.GroundChange.LimitFrameDatum
import Desingularization.LogResolution.FFiniteResolution.GroundChange.CoeffNormBounded
import Desingularization.LogResolution.FFiniteResolution.GroundChange.PivotBasis
import Desingularization.LogResolution.SphericallyCompleteFields.WoundnessUnderMap
import Desingularization.LogResolution.FFiniteResolution.GroundChange.RelationRigidity
import Desingularization.LogResolution.OrthonormalPBasis.UnipotentCoordinateTower
import Desingularization.LogResolution.OrthonormalPBasis.GenericUnitriangular
import Desingularization.LogResolution.OrthonormalPBasis.ScaledUltralimit
import Desingularization.LogResolution.UniformizationStates.TriangularFrames
import Desingularization.OrthogonalPBasis.AsymptoticConeField
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.CompleteValuedFields.NonarchimedeanPBasisDefs
import Desingularization.LogResolution.UniformizationStates.PolynomialActions
import Desingularization.LogResolution.UniformizationStates.TensorSpectrumConnected
import Desingularization.CompleteValuedFields.AmalgamationDefs
import Desingularization.CompleteValuedFields.GaussField
import Desingularization.HahnEmbedding.AlgebraicMatroidGeometry
import Desingularization.OrthogonalPBasis.TaylorMap
import Desingularization.LogResolution.OrthonormalPBasis.TaylorWindowData
import Desingularization.LogResolution.OrthonormalPBasis.TaylorBoundedHom
import Desingularization.LogResolution.SphericallyCompleteFields.IsometricEmbeddingPair
import Desingularization.LogResolution.SphericallyCompleteFields.PerfectClosureImage
import Desingularization.LogResolution.LocalMonomialization.ValuationCharts
import Desingularization.WeightedSupNorm.UltrametricNormFractionField
import Desingularization.WeightedSupNorm.PthRootDecomposition
import Desingularization.LogResolution.SphericallyCompleteFields.ValuationSubringMap
import Desingularization.LogResolution.SphericallyCompleteFields.NormedResidueField
import Desingularization.LogResolution.UniformizationStates.IsometricAmalgamation
import Desingularization.LogResolution.UniformizationStates.MaximalImmediateExtension
import Desingularization.LogResolution.OrthonormalPBasis.CompleteWoundSetting
import Desingularization.LogResolution.PurelyInseparableApproximation.OrthonormalFlagBasis
import Desingularization.LogResolution.UniformizationStates.ConvergentArcs
import Desingularization.LogResolution.IsometricExtensions.FiberSystem
import Desingularization.LogResolution.IsometricExtensions.PartialDerivativeCoeffBounds
import Desingularization.LogResolution.AdditivePolynomials.SeriesEvaluationMultiplicative
import Desingularization.LogResolution.AdditivePolynomials.SeriesEvaluation
import Desingularization.CompleteValuedFields.TruncBoxSeries
import Desingularization.CompleteValuedFields.TranslateSubst
import Desingularization.WeightedSupNorm.GaussField
import Desingularization.WeightedSupNorm.ResidueFieldEmbedding
import Desingularization.WeightedSupNorm.UltrafilterVanishingIdeal
import Desingularization.LogResolution.PurelyInseparableApproximation.TaylorPointEvaluation
import Desingularization.HahnEmbedding.LeadingTermGraph
import Desingularization.LogResolution.PurelyInseparableApproximation.ApproxOrthogonalFamily
import Desingularization.LogResolution.PurelyInseparableApproximation.BoxCoefficients
import Desingularization.LogResolution.IsometricExtensions.NormResidue
import Desingularization.LogResolution.IsometricExtensions.TaylorRingHomConstruction
import Desingularization.LogResolution.IsometricExtensions.DisplacedTaylorRingHom
import Desingularization.LogResolution.IsometricExtensions.RealHahnSeriesField
import Desingularization.LogResolution.UniformizationStates.OrthonormalFamily
import Desingularization.LogResolution.UniformizationStates.FiberPoints
import Desingularization.LogResolution.UniformizationStates.ImmediateConnectedness
import Desingularization.LogResolution.UniformizationStates.RelativeAlgebraicClosure
import Desingularization.HahnEmbedding.HahnSeriesAlgClosed
import Desingularization.LogResolution.UniformizationStates.ClosureAlgebraicClosure
import Desingularization.LogResolution.UniformizationStates.OrthonormalPowerBasis
import Desingularization.CompleteValuedFields.SupNormEvalTsum
import Desingularization.CompleteValuedFields.BoundedSeriesFractionField
import Desingularization.LogResolution.FFiniteResolution.GroundChange.RelationIdeal
import Desingularization.LogResolution.ContractionFlows.CoefficientMap
universe u

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ResidualIndependence.AmbientFrame
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames MvPowerSeries

variable {p : ℕ} {E κ H : Type u} [NormedField E] [IsUltrametricDist E] [Field κ] [NormedField H]

noncomputable def frameRelationSeries (F : FrobeniusFiniteFrame p E κ) (τ : E →+* H) (B : Matrix (Fin F.m) (Fin F.m) H)
    (al₂ : κ →+* MvPowerSeries (Fin F.m ⊕ Fin F.M1) H) (i : Fin F.nf) : MvPowerSeries (Fin F.m) H :=
  restrictYZero (MvPolynomial.eval₂ al₂ (frameLinearForms B (F.a.map τ)) (F.f i))

noncomputable def residueNorm (F : FrobeniusFiniteFrame p E κ) (τ : E →+* H) (B : Matrix (Fin F.m) (Fin F.m) H)
    (al₂ : κ →+* MvPowerSeries (Fin F.m ⊕ Fin F.M1) H) (g : MvPowerSeries (Fin F.m) H) : ℝ :=
  ⨅ q : {q : (Fin F.nf → MvPowerSeries (Fin F.m) H) × MvPowerSeries (Fin F.m) H //
      (∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (q.1 i)) ∧ Desingularization.NonarchimedeanAnalysis.IsRestricted q.2},
    Desingularization.NonarchimedeanAnalysis.supNorm (g + ∑ i, q.1.1 i * frameRelationSeries F τ B al₂ i + q.1.2 * (X ⟨0, F.m_pos⟩ - 1))

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ResidualIndependence.AmbientFrame
