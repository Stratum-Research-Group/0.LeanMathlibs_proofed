import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.SubalgebraSpecProperties
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.Frame
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.PointwiseInvariants
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.AdditiveLawExpansion
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PresentationChains.PresentationFamilies
import Desingularization.LogResolution.ThickLocalUniformization.LocalUniformizationThick
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LocalSubalgebra
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LaurentMonomialResidues
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PDegree
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.NullCover
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.NullChartOfCharPrime
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.NullPresentationChart
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.ResidueFieldPBasis
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.SubalgebraSpecPropertiesHold
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.VarietyProperties
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.GradedChartLocalization
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.ChainsAndGaussPoints
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.NormalizedBlowupChart
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ToricResolution.StrictlyStablePullback
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ToricResolution.CodimBoundOneVariableCube
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.CodimensionBounds.ChainMovesConstants
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ToricResolution.LogChartProperties
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.NormalizationFinite
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.NormalizedBlowupVariety
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LogCharts
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRange
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RankCodimension
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.LogRegularFFinite
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.TaylorCoeffJacobian
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.PolydiscInvariance
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisLiftUniqueness
import Desingularization.LogResolution.FFiniteResolution.PBasis.PCombinations
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.BotSubalgebraHom
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisDifferentialDeterminant
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.TorusFamilies.CharacterMonomial
import Desingularization.LogResolution.TorusFamilies.TorificCharts
import Desingularization.LogResolution.TorusFamilies.LaurentMonomialUnit
import Desingularization.LogResolution.ValuationCharts.ResidueTranscendence
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.LogChartRing
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisPropositions
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFiniteEquivalences
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRangeFinrank
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.ChartLocalization
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.PowerSeriesCoeffSpan
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.ChartRegularityProperties
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.IdealProductPower
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.TorificMonoid
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LocalToricProperties
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.PthPowerSubfield
import Desingularization.NormalizedBlowupModels.ToricLogRegularity
import Desingularization.LogResolution.FFiniteResolution.FrobeniusFinite.FrobeniusFinite
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.SubringOfPowers
import Desingularization.LogResolution.LogChartAlgebra.LocalSubrings
import Desingularization.LogResolution.LocalPrincipalization.SncPrincipalization
import Desingularization.LogResolution.LogChartAlgebra.LogCharts
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.TaylorMapUniqueness
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LogResolution.LogChartAlgebra.AdjoinMonomials
import Desingularization.LogResolution.PresentationChains.BallPresentationsTorification
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasis
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.SplitMonoidChart
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.IntegerPairingSaturation
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.TaylorChartData
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisFractionRing
import Desingularization.LogResolution.FunctionFieldModels.SchemeCharts
import Desingularization.LogResolution.FunctionFieldModels.FunctionFieldModels
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
import Desingularization.LogResolution.TorusFamilies.PowerGradedCharts
import Desingularization.LogResolution.TorusFamilies.FreeProdEquiv
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.IntegerMonomials
import Desingularization.LogResolution.LocalizedFrames.LogBlowupWallIdeals
import Desingularization.LogResolution.TorusFamilies.CharacterUnits
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.FaceComplementPrime
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.RestrictionToStratumClosure
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.TorusActionDirectSum
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.TorusActionHomogeneousSubalgebra
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.MonomialSubmodules
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.ChartGrading
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.IntegralClosureIdealValuation
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.RealValuationPoint
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.ValuativePointCenter
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.CentersInNormalizedBlowup
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.BoundedNonarchimedeanAbsValue
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PresentationChains.TorusVarietyWithBoundary
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PresentationChains.ToricResolutionHypotheses
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.FlattenPowerSeries
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.SumVariableSplit
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.LiftCoeffs
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.TorusScalingAction
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LatticeCoversModulo
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.StarSubdivisionCone
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.OrderLattice
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.NormalizedBlowupUnitIdeal
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.SaturatedAdjoinSubmonoid
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.ConeFacesAndNormalFan
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LogChartData
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.LocalResolutionHypotheses
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RationalMonomialScaling
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PGeneratingSets
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.MonomialCoordinates
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.CubeFamily
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeChartRadical
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeChartConditions
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RescaleDivSeries
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.RadiusFunction
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.WeightGradingWalls
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.StalkSpanImages
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.LeadingMonomials
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.GaussPointCharacterization
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.DualNumberDerivations
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisComponents
import Desingularization.LogResolution.FFiniteResolution.PBasis.RegularLocalFormCoefficients
import Desingularization.LogResolution.FFiniteResolution.PBasis.SmallValuationOfResidueLift
import Desingularization.LogResolution.FFiniteResolution.PBasis.FormallySmoothOfPBasis
import Desingularization.LogResolution.FFiniteResolution.PBasis.RegularityCriterionOfFormallySmooth
import Desingularization.LogResolution.FFiniteResolution.PBasis.LiftModPow
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CoeffSeriesDerivation
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.InducedSeriesMaps
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RestrictionWords
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.HomogenizedSums
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.DimensionInduction
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeRenameCoefficients
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.AppendExponent
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.ResidueSeries
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.SpanInRadicalIn
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RatiosAlgebraicIndependence
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CompositionExpansionCoefficients
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.SumInrFinsupp
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.LiftCoefficients
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.AdjoinChartAlgebra
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.PowerSeriesCoeffsIn
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.WeightedTaylorCoeffExtension
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeWeightSubmodules
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.FormalGroupLaw
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.TorusVariables
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CompExpansionCoeff
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.DerivationCoeff
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.SpanRadicalDeterminant
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.RenameVariables
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.BaseTorusEmbedding
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.ConjugateTaylorMap
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.PowerSeriesCoefficientSubalgebra
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.TranslateVariables
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.BallBoundProperties
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.LocalHypothesesAndConclusions
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.GoodLocus.HasseOperatorsRegularChart
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.PureTranscendentalConstantCoeff
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.GaussPointOfGaussExtension
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.RestrictVars
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.GroupLaw
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.UnitBall
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.RenamePresentation
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.BlowupChartLocalRing
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.MapLogCoordinates
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.PushedPoint
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.TorusTranslations
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.CellDecomposition
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.PureTranscendentalSumCompl
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.WeightedIdealFactors
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.NormalizedTube
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.RelativeExtension
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.PointwiseTowerGerms
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.ClosedIdealClass
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.ValuationSpaceTower
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.PointwiseTower
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.RestrictResidue
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.CoefficientMatrixSeries
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.IdealRadicalSpan
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.ToricRefinement
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.DerivationOfExpansion
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.RegularLocalRingQuotient
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.AdjoinVariables
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.ModelControlsIdeal
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.RoundMember
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.RankBound
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.RescaledQuotientSeries
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.BoundedMove
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.DeterminedNear
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.PrincipalIdealPullback
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.RoundingInductionData
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.EmbeddedCube
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.LogChartData
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.DegreeZeroPart
universe u

section
open MvPowerSeries

namespace Desingularization.LogResolution.PBasisDegree.DominationNormalizedBlowup
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras

section
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem dominates_refl (R : Subalgebra k K) : Dominates R R := ⟨le_rfl, subset_rfl⟩

theorem dominates_trans {R₁ R₂ R₃ : Subalgebra k K} (h₁ : Dominates R₂ R₁) (h₂ : Dominates R₃ R₂) :
    Dominates R₃ R₁ := ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

theorem isLocalSubalgebra_comap (i : K →ₐ[k] L) {z : Subalgebra k L} (hz : IsLocalSubalgebra z) : IsLocalSubalgebra (z.comap i) := by
  intro x hx
  rw [Subalgebra.mem_comap] at hx
  rcases hz (i x) hx with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · left
    refine ⟨(Subalgebra.mem_comap _ _ _).2 h1, fun h => h2 (by simp [h]), ?_⟩
    rw [Subalgebra.mem_comap, map_inv₀]; exact h3
  · right
    refine ⟨(Subalgebra.mem_comap _ _ _).2 (by simpa using h1),
      fun h => h2 (by rw [← map_one i, ← map_sub, h, map_zero]), ?_⟩
    rw [Subalgebra.mem_comap, map_inv₀, map_sub, map_one]; exact h3

theorem dominates_comap_of_dominates_map (i : K →ₐ[k] L) {R : Subalgebra k L} {y : Subalgebra k K}
    (h : Dominates R (y.map i)) : Dominates (R.comap i) y := by
  refine ⟨fun f hf => h.1 ⟨f, hf, rfl⟩, fun f hf => ?_⟩
  have h1 : i f ∈ nonUnitsIn (y.map i) := by
    refine ⟨⟨f, hf.1, rfl⟩, fun hu => hf.2 ?_⟩
    obtain ⟨g, hg, hge⟩ := hu.2.2
    have hf0 : f ≠ 0 := fun h0 => hu.2.1 (by rw [h0, map_zero])
    have : g = f⁻¹ := by
      apply i.toRingHom.injective
      show i g = i f⁻¹
      rw [map_inv₀]; exact hge
    exact ⟨hf.1, hf0, this ▸ hg⟩
  have h2 := h.2 h1
  refine ⟨h2.1, fun hu => h2.2 ⟨h2.1, fun h0 => hu.2.1 (i.toRingHom.injective (by simpa using h0)), ?_⟩⟩
  have := hu.2.2
  rw [Subalgebra.mem_comap, map_inv₀] at this
  exact this

theorem below (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (i : K →ₐ[k] L) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X)
    {A : Subalgebra k K} (hAX : spec A ⊆ X) {R : Subalgebra k L} (hR : IsLocalSubalgebra R)
    (hAR : ∀ a ∈ A, i a ∈ R) :
    ∃ x ∈ spec A, Dominates (R.comap i) x ∧ (∀ x' ∈ X, Dominates (R.comap i) x' → x' = x) ∧
      ∀ y ∈ x, ∃ a ∈ A, ∃ b ∈ A, IsUnitIn R (i b) ∧ y = a / b := by
  have hloc := isLocalSubalgebra_comap i hR
  have hle : A ≤ R.comap i := fun a ha => hAR a ha
  obtain ⟨x, ⟨hx, hdom⟩, -⟩ := hB.centre hloc hle
  refine ⟨x, hx, hdom, fun x' hx' hd' => hV.dom_eq hX hx' (hAX hx) hloc hd' hdom, ?_⟩
  intro y hy
  obtain ⟨-, -, hfr⟩ := (hB.spec_iff.1 hx)
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hfr y hy
  refine ⟨a, ha, b, hb, ⟨hdom.1 hbu.1, fun h0 => hbu.2.1 (i.toRingHom.injective (by simpa using h0)), ?_⟩, rfl⟩
  have := hdom.1 hbu.2.2
  rw [Subalgebra.mem_comap, map_inv₀] at this
  exact this

end

section
variable {k L : Type u} [Field k] [Field L] [Algebra k L] {σ : Type}

noncomputable def liftCoeffs (R : Subalgebra k L) (F : MvPowerSeries σ L) (h : ∀ d, coeff d F ∈ R) :
    MvPowerSeries σ R := fun d => ⟨coeff d F, h d⟩

theorem map_val_liftCoeffs (R : Subalgebra k L) (F : MvPowerSeries σ L) (h : ∀ d, coeff d F ∈ R) :
    MvPowerSeries.map R.val.toRingHom (liftCoeffs R F h) = F := by
  ext d; rfl

theorem coeff_mem_of_mem_spec (hB : SubalgebraSpecProperties k) (τ : L →+* MvPowerSeries σ L) (h0 : ∀ f, constantCoeff (τ f) = f)
    {O R : Subalgebra k L} (hO : ∀ f ∈ O, ∀ d, coeff d (τ f) ∈ O) (hR : R ∈ spec O) :
    ∀ f ∈ R, ∀ d, coeff d (τ f) ∈ R := by
  obtain ⟨-, hOR, hfr⟩ := hB.spec_iff.1 hR
  intro f hf
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hfr f hf
  have hRa : ∀ d, coeff d (τ a) ∈ R := fun d => hOR (hO a ha d)
  have hRb : ∀ d, coeff d (τ b) ∈ R := fun d => hOR (hO b hb d)
  let Fa := liftCoeffs R (τ a) hRa
  let Fb := liftCoeffs R (τ b) hRb
  have hcu : IsUnit (constantCoeff Fb) := by
    have hc : ((constantCoeff Fb : R) : L) = b := by
      show coeff 0 (τ b) = b
      rw [coeff_zero_eq_constantCoeff_apply, h0]
    have h1 : constantCoeff Fb * (⟨b⁻¹, hbu.2.2⟩ : R) = 1 := Subtype.ext (by
      show ((constantCoeff Fb : R) : L) * b⁻¹ = 1
      rw [hc]; exact mul_inv_cancel₀ hbu.2.1)
    exact ⟨⟨constantCoeff Fb, ⟨b⁻¹, hbu.2.2⟩, h1, by rw [mul_comm]; exact h1⟩, rfl⟩
  obtain ⟨u, hu⟩ := (MvPowerSeries.isUnit_iff_constantCoeff.2 hcu)
  have hb0 : b ≠ 0 := hbu.2.1
  let w : MvPowerSeries σ R := ((u⁻¹ : (MvPowerSeries σ R)ˣ) : MvPowerSeries σ R)
  have key : τ (a / b) = MvPowerSeries.map R.val.toRingHom (Fa * w) := by
    have e1 : τ (a / b) * τ b = τ a := by rw [← map_mul, div_mul_cancel₀ _ hb0]
    have e2 : τ b * MvPowerSeries.map R.val.toRingHom w = 1 := by
      have : τ b = MvPowerSeries.map R.val.toRingHom (u : MvPowerSeries σ R) := by
        rw [hu]; exact (map_val_liftCoeffs R _ hRb).symm
      rw [this, ← map_mul, Units.mul_inv, map_one]
    rw [map_mul, map_val_liftCoeffs R _ hRa, ← e1, mul_assoc, e2, mul_one]
  intro d
  rw [key]
  exact (coeff d (Fa * w)).2

end
end Desingularization.LogResolution.PBasisDegree.DominationNormalizedBlowup

end

section
open MvPowerSeries

namespace Desingularization.LogResolution.PBasisDegree.DominationNormalizedBlowup
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras

section
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem spanIn_subset_of_le {R R' : Subalgebra k L} (hle : R' ≤ R) {S T : Set L} (h : S ⊆ spanIn R T) :
    spanIn R' S ⊆ spanIn R T := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h hx
  | zero => exact (Submodule.span R T).zero_mem
  | add x y _ _ hx hy => exact (Submodule.span R T).add_mem hx hy
  | smul r x _ hx =>
    show (r : L) * x ∈ Submodule.span R T
    exact (Submodule.span R T).smul_mem (⟨r, hle r.2⟩ : R) hx

theorem mul_mem_spanIn_singleton {R : Subalgebra k L} {r g : L} (hr : r ∈ R) : r * g ∈ spanIn R {g} :=
  (Submodule.span R ({g} : Set L)).smul_mem (⟨r, hr⟩ : R) (Submodule.subset_span rfl)

variable (hV : VarietyProperties k) (i : K →ₐ[k] L) {XB : BirationalSpace k K} (hXB : IsNormalSeparatedVariety XB) {XC : BirationalSpace k L}
  (hXC : ∀ R'' ∈ XC, ∃ y ∈ XB, Dominates R'' (y.map i))
  {XF : BirationalSpace k L} (hOv : ∀ R ∈ XF, ∃ R'' ∈ XC, Dominates R R'')
  {R : Subalgebra k L} (hRF : R ∈ XF) (hR : IsLocalSubalgebra R) {x : Subalgebra k K} (hxX : x ∈ XB)
  (hxd : Dominates (R.comap i) x)
include hV hXB hXC hOv hRF hR hxX hxd

theorem eq_of_dominates_map {R'' : Subalgebra k L} (hR'' : Dominates R R'') {y : Subalgebra k K} (hy : y ∈ XB)
    (hdy : Dominates R'' (y.map i)) : y = x :=
  hV.dom_eq hXB hy hxX (isLocalSubalgebra_comap i hR) (dominates_comap_of_dominates_map i (dominates_trans hdy hR'')) hxd

theorem pullback_pullbackIdeal_eq_spanIn_image (I : IdealSheaf k K) : pullback XC (pullbackIdeal i XB I) R = spanIn R (i '' I x) := by
  apply Set.Subset.antisymm
  · refine spanIn_subset_of_le le_rfl ?_
    rintro g ⟨R'', hR''C, hdom, hg⟩
    refine spanIn_subset_of_le hdom.1 ?_ hg
    rintro _ ⟨y, hy, hdy, h, hh, rfl⟩
    have := eq_of_dominates_map hV i hXB hXC hOv hRF hR hxX hxd hdom hy hdy
    subst this
    exact Submodule.subset_span ⟨h, hh, rfl⟩
  · intro g hg
    obtain ⟨R'', hR''C, hdom⟩ := hOv R hRF
    obtain ⟨y, hy, hdy⟩ := hXC R'' hR''C
    have := eq_of_dominates_map hV i hXB hXC hOv hRF hR hxX hxd hdom hy hdy
    subst this
    refine spanIn_subset_of_le le_rfl ?_ hg
    rintro _ ⟨h, hh, rfl⟩
    exact Submodule.subset_span ⟨R'', hR''C, hdom, Submodule.subset_span ⟨y, hy, hdy, h, hh, rfl⟩⟩

theorem pullback_eq_spanIn_singleton_of_pullbackIdeal {πB : IdealSheaf k K} {πC πF : IdealSheaf k L} (hπC : ∀ R'' ∈ XC, πC R'' = pullbackIdeal i XB πB R'')
    (hXFv : IsNormalSeparatedVariety XF) (hπF : ∀ R ∈ XF, πF R = pullback XC πC R) {ϖ : K} (hϖ : πB x = spanIn x {ϖ}) :
    pullback XF πF R = spanIn R {i ϖ} := by
  have hpb : pullback XC (pullbackIdeal i XB πB) R = spanIn R {i ϖ} := by
    rw [pullback_pullbackIdeal_eq_spanIn_image hV i hXB hXC hOv hRF hR hxX hxd, hϖ]
    apply Set.Subset.antisymm
    · refine spanIn_subset_of_le le_rfl ?_
      rintro _ ⟨h, hh, rfl⟩
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hh
      show i ((r : K) * ϖ) ∈ _
      rw [map_mul]
      exact mul_mem_spanIn_singleton (hxd.1 r.2)
    · refine spanIn_subset_of_le le_rfl ?_
      rintro _ rfl
      exact Submodule.subset_span ⟨ϖ, Submodule.subset_span rfl, rfl⟩
  have hC : pullback XC πC R = pullback XC (pullbackIdeal i XB πB) R := by
    unfold pullback
    congr 2
    ext g
    constructor
    · rintro ⟨R'', h1, h2, h3⟩; exact ⟨R'', h1, h2, hπC R'' h1 ▸ h3⟩
    · rintro ⟨R'', h1, h2, h3⟩; exact ⟨R'', h1, h2, (hπC R'' h1).symm ▸ h3⟩
  rw [← hpb, ← hC]
  apply Set.Subset.antisymm
  · refine spanIn_subset_of_le le_rfl ?_
    rintro g ⟨R', hR'F, hdom, hg⟩
    have : R' = R := hV.dom_eq hXFv hR'F hRF hR hdom (dominates_refl R)
    subst this
    rw [hπF R' hR'F] at hg
    exact hg
  · intro g hg
    refine Submodule.subset_span ⟨R, hRF, dominates_refl R, ?_⟩
    rw [hπF R hRF]; exact hg

end

theorem mem_pullback_of_eq_spanIn_singleton {k K : Type u} [Field k] [Field K] [Algebra k K] {X : BirationalSpace k K} {π : IdealSheaf k K}
    {x : Subalgebra k K} (hx : x ∈ X) {ϖ : K} (hϖ : π x = spanIn x {ϖ}) : ϖ ∈ pullback X π x :=
  Submodule.subset_span ⟨x, hx, dominates_refl x, by rw [hϖ]; exact Submodule.subset_span rfl⟩

theorem pow_mem_powIdeal {k K : Type u} [Field k] [Field K] [Algebra k K] {I : IdealSheaf k K} {x : Subalgebra k K}
    {ϖ : K} (h : ϖ ∈ I x) (n : ℕ) : ϖ ^ n ∈ powIdeal I n x := by
  show ϖ ^ n ∈ ((Submodule.span x (I x)) ^ n : Submodule x K)
  exact Submodule.pow_mem_pow _ (Submodule.subset_span h) n

end Desingularization.LogResolution.PBasisDegree.DominationNormalizedBlowup

end

section
namespace Desingularization.LogResolution.PBasisDegree.DominationNormalizedBlowup
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras

variable {k : Type u} [Field k]

theorem exists_dominates_of_mem_normalizedBlowup {K : Type u} [Field K] [Algebra k K] {X : BirationalSpace k K} {J : IdealSheaf k K} {R : Subalgebra k K}
    (h : R ∈ normalizedBlowup X J) : ∃ R₀ ∈ X, Dominates R R₀ := by
  obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩ := h
  exact ⟨R₀, hR₀, hd⟩

theorem exists_mem_space_dominated_of_isCubeOneVariable {B C : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LocalizedFrame k} {i : B.K →ₐ[k] C.K} {lam : C.K} {N₁ : ℕ}
    (hcube : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.IsCubeOneVariable B C i lam N₁) : ∀ R'' ∈ C.F.X, ∃ y ∈ B.F.X, Dominates R'' (y.map i) := by
  intro R'' hR''
  rw [hcube.X_eq] at hR''
  obtain ⟨y, hy, hd, -⟩ := hR''
  exact ⟨y, hy, hd⟩

theorem exists_dominated_point_of_mem_space (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) {B C : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LocalizedFrame k} {i : B.K →ₐ[k] C.K} {lam : C.K} {N₁ : ℕ}
    (hcube : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.IsCubeOneVariable B C i lam N₁) {F' : TorusVarietyWithBoundary k C.K C.j} {c' : PresentationChain F' F'.X} {sl : IdealSheaf k C.K}
    (hloc : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.IsLocalization C.F F' C.c c' sl) (hsub : F'.X ⊆ normalizedBlowup C.F.X sl)
    {A : Subalgebra k B.K} (hAX : spec A ⊆ B.F.X) {ϖ : B.K} (hϖ : ∀ y ∈ spec A, B.F.π y = spanIn y {ϖ})
    {R : Subalgebra k C.K} (hRF : R ∈ F'.X) (hR : IsLocalSubalgebra R) (hAR : ∀ a ∈ A, i a ∈ R) :
    ∃ x ∈ spec A, Dominates (R.comap i) x ∧ (∀ x' ∈ B.F.X, Dominates (R.comap i) x' → x' = x) ∧
      (∀ y ∈ x, ∃ a ∈ A, ∃ b ∈ A, IsUnitIn R (i b) ∧ y = a / b) ∧
      pullback F'.X F'.π R = spanIn R {i ϖ} ∧
      (∀ I : IdealSheaf k B.K, pullback C.F.X (pullbackIdeal i B.F.X I) R = spanIn R (i '' I x)) ∧
      ϖ ∈ pullback B.F.X B.F.π x := by
  obtain ⟨x, hx, hxd, huniq, hfr⟩ := below hB hV i B.F.var hAX hR hAR
  have hOv : ∀ R ∈ F'.X, ∃ R'' ∈ C.F.X, Dominates R R'' := fun R hR => exists_dominates_of_mem_normalizedBlowup (hsub hR)
  refine ⟨x, hx, hxd, huniq, hfr, ?_, fun I => pullback_pullbackIdeal_eq_spanIn_image hV i B.F.var (exists_mem_space_dominated_of_isCubeOneVariable hcube) hOv hRF hR (hAX hx)
    hxd I, mem_pullback_of_eq_spanIn_singleton (hAX hx) (hϖ x hx)⟩
  exact pullback_eq_spanIn_singleton_of_pullbackIdeal hV i B.F.var (exists_mem_space_dominated_of_isCubeOneVariable hcube) hOv hRF hR (hAX hx) hxd (fun R'' h => hcube.π_eq R'' h)
    F'.var (fun R h => hloc.π_eq R h) (hϖ x hx)

end Desingularization.LogResolution.PBasisDegree.DominationNormalizedBlowup

end

section
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.PresentationCommutation
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations

section
variable {k L : Type*} [Field k] [Field L] [Algebra k L] {σ : Type*}

theorem mem_span_singleton_iff_exists_mul (R : Subalgebra k L) (lam x : L) :
    x ∈ Submodule.span R ({lam} : Set L) ↔ ∃ r ∈ R, x = lam * r := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, by rw [Subalgebra.smul_def, smul_eq_mul, mul_comm]⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨⟨r, hr⟩, by rw [Subalgebra.smul_def, smul_eq_mul, mul_comm]⟩

theorem coeff_div_eq_mul_of_coeff_eq_mul (R : Subalgebra k L) (lam : L) (Q : L →+* MvPowerSeries σ L)
    (hkeep : ∀ f ∈ R, ∀ d, coeff d (Q f) ∈ R) {a b : L} (ha : a ∈ R) (hb0 : b ≠ 0) (hb' : b⁻¹ ∈ R)
    (hma : ∀ d, d ≠ 0 → ∃ r ∈ R, coeff d (Q a) = lam * r)
    (hmb : ∀ d, d ≠ 0 → ∃ r ∈ R, coeff d (Q b) = lam * r)
    (h0 : ∀ f, constantCoeff (Q f) = f) :
    ∀ d, d ≠ 0 → ∃ r ∈ R, coeff d (Q (a / b)) = lam * r := by
  classical
  intro d hd
  rw [← mem_span_singleton_iff_exists_mul]
  set S : Submodule R L := Submodule.span R ({lam} : Set L)
  have hab : a / b ∈ R := by rw [div_eq_mul_inv]; exact R.mul_mem ha hb'
  set F := Q (a / b) with hF
  have hQa : Q a = F * Q b := by rw [hF, ← map_mul, div_mul_cancel₀ _ hb0]
  have hU : ∀ e, coeff e (F * (Q b - C b)) ∈ S := by
    intro e
    rw [coeff_mul]
    refine Submodule.sum_mem _ fun x _ => ?_
    by_cases hx : x.2 = 0
    · rw [hx, map_sub, coeff_zero_eq_constantCoeff_apply, h0, coeff_zero_C, sub_self, mul_zero]
      exact S.zero_mem
    · rw [map_sub, coeff_C, if_neg hx, sub_zero]
      obtain ⟨r, hr, he⟩ := hmb _ hx
      rw [he, mem_span_singleton_iff_exists_mul]
      exact ⟨coeff x.1 F * r, R.mul_mem (hkeep _ hab _) hr, by ring⟩
  have hFb : coeff d F * b ∈ S := by
    have e1 : coeff d F * b = coeff d (Q a) - coeff d (F * (Q b - C b)) := by
      rw [hQa, mul_sub, map_sub, coeff_mul_C]; ring
    rw [e1]
    refine S.sub_mem ?_ (hU d)
    obtain ⟨r, hr, he⟩ := hma d hd
    rw [he, mem_span_singleton_iff_exists_mul]; exact ⟨r, hr, rfl⟩
  have e2 : coeff d F = b⁻¹ * (coeff d F * b) := by field_simp
  rw [e2]
  have := S.smul_mem (⟨b⁻¹, hb'⟩ : R) hFb
  rwa [Subalgebra.smul_def, smul_eq_mul] at this

end

section
variable {L : Type*} [Field L]

theorem eq_single_of_degree_eq_one {n : Type*} (d : n →₀ ℕ) (h : d.degree = 1) : ∃ s, d = Finsupp.single s 1 := by
  classical
  have hd0 : d ≠ 0 := by
    intro h0; rw [h0] at h; simp at h
  obtain ⟨s, hs⟩ := Finsupp.ne_iff.1 hd0
  have e := Finsupp.single_add_erase s d
  have h2 : d.degree = d s + (d.erase s).degree := by
    conv_lhs => rw [← e]
    rw [map_add, Finsupp.degree_single]
  have hs1 : d s = 1 := by simp at hs; omega
  have he : (d.erase s).degree = 0 := by omega
  rw [Finsupp.degree_eq_zero_iff] at he
  refine ⟨s, ?_⟩
  rw [← e, he, add_zero, hs1]

theorem coeff_single_subst {m n : Type*} [Fintype m] (c : m → MvPowerSeries n L)
    (hc : ∀ s, constantCoeff (c s) = 0) (F : MvPowerSeries m L) (hF : constantCoeff F = 0) (l : n) :
    coeff (Finsupp.single l 1) (subst c F) =
      ∑ s, coeff (Finsupp.single s 1) F * coeff (Finsupp.single l 1) (c s) := by
  classical
  have hs : HasSubst c := hasSubst_of_constantCoeff_zero hc
  rw [coeff_subst hs]
  have hsupp : (Function.support fun d : m →₀ ℕ =>
      coeff d F • coeff (Finsupp.single l 1) (d.prod fun s e => c s ^ e)) ⊆
      ↑(Finset.univ.image fun s : m => Finsupp.single s 1) := by
    intro d hd
    simp only [Function.mem_support] at hd
    by_contra hnot
    apply hd
    by_cases h0 : d = 0
    · rw [h0, coeff_zero_eq_constantCoeff_apply, hF, zero_smul]
    · have hdeg : 2 ≤ d.degree := by
        by_contra hlt
        have hne : d.degree ≠ 0 := fun h => h0 ((Finsupp.degree_eq_zero_iff d).1 h)
        obtain ⟨s, rfl⟩ := eq_single_of_degree_eq_one d (by omega)
        exact hnot (by simp)
      have hord : (d.degree : ℕ∞) ≤ (d.prod fun s e => c s ^ e).order := by
        rw [Finsupp.prod]
        refine le_trans ?_ (le_order_prod _ _)
        show ((∑ i ∈ d.support, d i : ℕ) : ℕ∞) ≤ _
        push_cast
        exact Finset.sum_le_sum fun s _ => le_order_pow_of_constantCoeff_eq_zero _ (hc s)
      have hz : coeff (Finsupp.single l 1) (d.prod fun s e => c s ^ e) = 0 := by
        refine coeff_of_lt_order (lt_of_lt_of_le ?_ hord)
        rw [Finsupp.degree_single]
        exact_mod_cast (by omega : 1 < d.degree)
      rw [hz, smul_zero]
  rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_image]
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finsupp.prod_single_index (by rw [pow_zero]), pow_one, smul_eq_mul]
  · intro x _ y _ h
    exact Finsupp.single_left_injective one_ne_zero h

end

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.PresentationCommutation

end

section
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.PresentationCommutation
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations

section
variable {k L : Type u} [Field k] [Field L] [Algebra k L]

theorem constantCoeff_subst_of_constantCoeff_eq_zero {m n : Type*} [Finite m] (c : m → MvPowerSeries n L)
    (hc : ∀ s, constantCoeff (c s) = 0) (F : MvPowerSeries m L) :
    constantCoeff (subst c F) = constantCoeff F := by
  have hs := hasSubst_of_constantCoeff_zero hc
  have hg : F = C (constantCoeff F) + (F - C (constantCoeff F)) := by ring
  have hz : constantCoeff (F - C (constantCoeff F)) = 0 := by simp
  conv_lhs => rw [hg]
  rw [subst_add hs, subst_C, map_add, constantCoeff_subst_eq_zero hs hc hz]
  simp

theorem ringHom_eq_subst_expansion_of_pBasis (p : ℕ) [Fact p.Prime] [CharP L p] (P : LocalPresentation k L) (lam : L) (τ : Fin P.N → L)
    (hb : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Fin.snoc τ lam : Fin (P.N + 1) → L))
    (hτ : ∀ a, P.τ (τ a) = C (τ a) + C lam * X a) (hl : P.τ lam = C lam) {n : Type*}
    (c : Fin P.N → MvPowerSeries n L) (hc : ∀ a, constantCoeff (c a) = 0) (Φ : L →+* MvPowerSeries n L)
    (hΦ0 : ∀ f, constantCoeff (Φ f) = f) (hΦτ : ∀ a, Φ (τ a) = C (τ a) + C lam * c a) (hΦl : Φ lam = C lam) :
    ∀ f, Φ f = subst c (P.τ f) := by
  have hs : HasSubst c := hasSubst_of_constantCoeff_zero hc
  let ψ : L →+* MvPowerSeries n L := (substAlgHom hs).toRingHom.comp P.τ.toRingHom
  have hψ : ∀ f, ψ f = subst c (P.τ f) := fun f => substAlgHom_apply hs _
  have key : Φ = ψ := by
    refine AdditiveFormalGroupLaw.ringHom_ext_of_pBasis p (Fin.snoc τ lam : Fin (P.N + 1) → L) hb Φ ψ ?_ ?_
    · intro f
      rw [hψ, constantCoeff_subst_of_constantCoeff_eq_zero c hc, P.id0, hΦ0]
    · intro i
      refine Fin.lastCases ?_ (fun a => ?_) i
      · rw [Fin.snoc_last, hψ, hl, hΦl, subst_C]
      · rw [Fin.snoc_castSucc, hψ, hτ, hΦτ, subst_add hs, subst_mul hs, subst_C, subst_C, subst_X hs]
  intro f
  rw [key, hψ]

theorem hasCoeffsIn_C_inv_mul (R : Subalgebra k L) (lam : L) (hl0 : lam ≠ 0) {σ : Type} (F : MvPowerSeries σ L)
    (h : ∀ d, ∃ r ∈ R, coeff d F = lam * r) : HasCoeffsIn (R : Set L) ((C lam⁻¹ : MvPowerSeries σ L) * F) := by
  intro d
  obtain ⟨r, hr, e⟩ := h d
  rw [coeff_C_mul, e, ← mul_assoc, inv_mul_cancel₀ hl0, one_mul]
  exact hr

theorem det_mem (R : Subalgebra k L) {N : ℕ} (A : Matrix (Fin N) (Fin N) L) (h : ∀ i j, A i j ∈ R) :
    A.det ∈ R := by
  rw [Matrix.det_apply]
  refine Subalgebra.sum_mem _ fun σ _ => ?_
  rw [Units.smul_def]
  exact zsmul_mem (Subalgebra.prod_mem _ fun i _ => h _ _) _

theorem exists_isReparametrization_of_null (p : ℕ) [Fact p.Prime] [CharP L p] (R : Subalgebra k L) (P P' : LocalPresentation k L) (lam : L)
    (hl0 : lam ≠ 0) (hN : P'.N = P.N) (τ : Fin P.N → L) (τ' : Fin P'.N → L)
    (hb : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Fin.snoc τ lam : Fin (P.N + 1) → L))
    (hb' : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Fin.snoc τ' lam : Fin (P'.N + 1) → L))
    (hτ : ∀ a, P.τ (τ a) = C (τ a) + C lam * X a) (hτ' : ∀ a, P'.τ (τ' a) = C (τ' a) + C lam * X a)
    (hl : P.τ lam = C lam) (hl' : P'.τ lam = C lam)
    (hmv : ∀ a d, ∃ r ∈ R, coeff d (P'.τ (τ a) - C (τ a)) = lam * r)
    (hmv' : ∀ a d, ∃ r ∈ R, coeff d (P.τ (τ' a) - C (τ' a)) = lam * r) :
    ∃ c, IsReparametrization R c ∧ ∀ f, P'.τ f = subst c (P.τ f) := by
  classical
  set c : Fin P.N → MvPowerSeries (Fin P'.N) L := fun a => C lam⁻¹ * (P'.τ (τ a) - C (τ a)) with hcdef
  set c' : Fin P'.N → MvPowerSeries (Fin P.N) L := fun b => C lam⁻¹ * (P.τ (τ' b) - C (τ' b)) with hc'def
  have hc0 : ∀ a, constantCoeff (c a) = 0 := fun a => by
    simp only [hcdef, map_mul, map_sub, constantCoeff_C, P'.id0, sub_self, mul_zero]
  have hc0' : ∀ b, constantCoeff (c' b) = 0 := fun b => by
    simp only [hc'def, map_mul, map_sub, constantCoeff_C, P.id0, sub_self, mul_zero]
  have canc : ∀ {σ : Type} (F : MvPowerSeries σ L), C lam * (C lam⁻¹ * F) = F := fun F => by
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hl0, map_one, one_mul]
  have hcτ : ∀ a, P'.τ (τ a) = C (τ a) + C lam * c a := fun a => by rw [hcdef]; dsimp only; rw [canc]; ring
  have hcτ' : ∀ b, P.τ (τ' b) = C (τ' b) + C lam * c' b := fun b => by rw [hc'def]; dsimp only; rw [canc]; ring
  have heq := ringHom_eq_subst_expansion_of_pBasis p P lam τ hb hτ hl c hc0 P'.τ.toRingHom P'.id0 hcτ hl'
  have heq' := ringHom_eq_subst_expansion_of_pBasis p P' lam τ' hb' hτ' hl' c' hc0' P.τ.toRingHom P.id0 hcτ' hl
  have hs' : HasSubst c' := hasSubst_of_constantCoeff_zero hc0'
  have hcomp : ∀ a, subst c' (c a) = X a := by
    intro a
    have e1 := heq' (τ a)
    change P.τ (τ a) = subst c' (P'.τ (τ a)) at e1
    rw [hτ, hcτ, subst_add hs', subst_mul hs', subst_C, subst_C] at e1
    have e2 := congrArg (fun F => C lam⁻¹ * (F - C (τ a))) e1
    simp only [add_sub_cancel_left] at e2
    rw [← mul_assoc, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hl0, map_one, one_mul, one_mul] at e2
    exact e2.symm
  have hlin : ∀ a l : Fin P.N, ∑ b, coeff (Finsupp.single b 1) (c a) * coeff (Finsupp.single l 1) (c' b) =
      if a = l then 1 else 0 := by
    intro a l
    rw [← coeff_single_subst c' hc0' (c a) (hc0 a) l, hcomp, coeff_X]
    by_cases h : a = l
    · subst h; simp
    · rw [if_neg h, if_neg]
      intro h'; exact h (Finsupp.single_left_injective one_ne_zero h').symm
  have hcR : ∀ a, HasCoeffsIn (R : Set L) (c a) := fun a => hasCoeffsIn_C_inv_mul R lam hl0 _ (hmv a)
  have hcR' : ∀ b, HasCoeffsIn (R : Set L) (c' b) := fun b => hasCoeffsIn_C_inv_mul R lam hl0 _ (hmv' b)
  refine ⟨c, ⟨fun a => ⟨hcR a, hc0 a⟩, hN, ?_⟩, heq⟩
  set A : Matrix (Fin P.N) (Fin P.N) L :=
    Matrix.of fun i l => coeff (Finsupp.single (Fin.cast hN.symm l) 1) (c i) with hA
  set B : Matrix (Fin P.N) (Fin P.N) L :=
    Matrix.of fun l j => coeff (Finsupp.single j 1) (c' (Fin.cast hN.symm l)) with hB
  have hAB : A * B = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, ← hlin i j]
    simp only [hA, hB, Matrix.of_apply]
    exact Fintype.sum_equiv (finCongr hN.symm) _ _ (fun l => rfl)
  have hdA : A.det ∈ R := det_mem R A fun i l => hcR i _
  have hdB : B.det ∈ R := det_mem R B fun l j => hcR' _ _
  have hdet : A.det * B.det = 1 := by rw [← Matrix.det_mul, hAB, Matrix.det_one]
  refine ⟨hdA, fun h0 => by rw [h0, zero_mul] at hdet; exact zero_ne_one hdet, ?_⟩
  rw [← eq_inv_of_mul_eq_one_right hdet]
  exact hdB

end

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.PresentationCommutation

end

section
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.PresentationCommutation
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations

section
variable {k L : Type u} [Field k] [Field L] [Algebra k L]

noncomputable def doubleExpansionHom {σ₁ σ₂ : Type} (τ₁ : L →+* MvPowerSeries σ₁ L) (τ₂ : L →+* MvPowerSeries σ₂ L) :
    L →+* MvPowerSeries (σ₁ ⊕ σ₂) L :=
  (AdditiveFormalGroupLaw.flattenHom σ₁ σ₂ L).comp ((MvPowerSeries.map τ₁).comp τ₂)

theorem compExpansion_eq_doubleExpansionHom {σ₁ σ₂ : Type} (τ₁ : L →+* MvPowerSeries σ₁ L) (τ₂ : L →+* MvPowerSeries σ₂ L) (f : L) :
    Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.compExpansion τ₁ τ₂ f = doubleExpansionHom τ₁ τ₂ f := by
  ext d
  simp only [doubleExpansionHom, RingHom.comp_apply, AdditiveFormalGroupLaw.flattenHom_apply, AdditiveFormalGroupLaw.coeff_flatten, coeff_map]
  rfl

theorem constantCoeff_doubleExpansionHom {σ₁ σ₂ : Type} (τ₁ : L →+* MvPowerSeries σ₁ L) (τ₂ : L →+* MvPowerSeries σ₂ L)
    (h₁ : ∀ f, constantCoeff (τ₁ f) = f) (h₂ : ∀ f, constantCoeff (τ₂ f) = f) (f : L) :
    constantCoeff (doubleExpansionHom τ₁ τ₂ f) = f := by
  simp only [doubleExpansionHom, RingHom.comp_apply, AdditiveFormalGroupLaw.flattenHom_apply, AdditiveFormalGroupLaw.constantCoeff_flatten, constantCoeff_map,
    h₁, h₂]

theorem equivMapDomain_sumComm_equivMapDomain_sumComm {σ₁ σ₂ : Type} (d : (σ₁ ⊕ σ₂) →₀ ℕ) :
    Finsupp.equivMapDomain (Equiv.sumComm σ₂ σ₁) (Finsupp.equivMapDomain (Equiv.sumComm σ₁ σ₂) d) = d := by
  ext x
  simp [Finsupp.equivMapDomain_apply]

theorem coeff_rename_sumComm {σ₁ σ₂ : Type} (G : MvPowerSeries (σ₁ ⊕ σ₂) L) (d : (σ₁ ⊕ σ₂) →₀ ℕ) :
    coeff (Finsupp.equivMapDomain (Equiv.sumComm σ₁ σ₂) d) (rename (Equiv.sumComm σ₁ σ₂).toEmbedding G) =
      coeff d G := by
  have e : Finsupp.equivMapDomain (Equiv.sumComm σ₁ σ₂) d =
      Finsupp.embDomain (Equiv.sumComm σ₁ σ₂).toEmbedding d := by
    ext x
    rw [Finsupp.equivMapDomain_apply]
    obtain ⟨y, rfl⟩ := (Equiv.sumComm σ₁ σ₂).surjective x
    have h1 := Finsupp.embDomain_apply_self (Equiv.sumComm σ₁ σ₂).toEmbedding d y
    rw [Equiv.toEmbedding_apply] at h1
    rw [h1, Equiv.symm_apply_apply]
  rw [e, coeff_embDomain_rename]

theorem sumFinsuppEquivProdFinsupp_equivMapDomain_sumComm {σ₁ σ₂ : Type} (d : (σ₁ ⊕ σ₂) →₀ ℕ) :
    Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.equivMapDomain (Equiv.sumComm σ₁ σ₂) d) =
      ((Finsupp.sumFinsuppEquivProdFinsupp d).2, (Finsupp.sumFinsuppEquivProdFinsupp d).1) := by
  refine Prod.ext ?_ ?_ <;> ext x <;>
    simp [Finsupp.equivMapDomain_apply]

theorem presentationsCommute_of_identities_on_isPBasis (p : ℕ) [Fact p.Prime] [CharP L p] (R : Subalgebra k L) (P Q : LocalPresentation k L) {D : ℕ}
    (t : Fin D → L) (ht : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p t) (g : Fin Q.N → MvPowerSeries (Fin P.N ⊕ Fin Q.N) L)
    (hg1 : ∀ i, HasCoeffsIn (R : Set L) (g i) ∧ ∀ d : (Fin P.N ⊕ Fin Q.N) →₀ ℕ,
      (Finsupp.sumFinsuppEquivProdFinsupp d).1 = 0 → coeff d (g i) = coeff d (X (Sum.inr i)))
    (hg2 : ∀ i, ∀ d : (Fin P.N ⊕ Fin Q.N) →₀ ℕ, (Finsupp.sumFinsuppEquivProdFinsupp d).2 = 0 →
      coeff d (g i) = 0)
    (hbas : ∀ b, (fun d => Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.compExpansion Q.τ P.τ (t b) (Finsupp.equivMapDomain (Equiv.sumComm _ _) d)) =
      subst (Sum.elim (fun i => X (Sum.inl i)) g) (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.compExpansion P.τ Q.τ (t b))) :
    PresentationsCommute R P Q := by
  refine ⟨g, hg1, hg2, ?_⟩
  set sb : Fin P.N ⊕ Fin Q.N → MvPowerSeries (Fin P.N ⊕ Fin Q.N) L := Sum.elim (fun i => X (Sum.inl i)) g
    with hsbdef
  have hsb0 : ∀ s, constantCoeff (sb s) = 0 := by
    rintro (i | i)
    · simp [sb]
    · simp only [sb, Sum.elim_inr]
      rw [← coeff_zero_eq_constantCoeff_apply]
      exact hg2 i 0 (by simp)
  have hs : HasSubst sb := hasSubst_of_constantCoeff_zero hsb0
  let Φ1 : L →+* MvPowerSeries (Fin Q.N ⊕ Fin P.N) L := doubleExpansionHom Q.τ.toRingHom P.τ.toRingHom
  let Φ2 : L →+* MvPowerSeries (Fin Q.N ⊕ Fin P.N) L :=
    (rename (Equiv.sumComm (Fin P.N) (Fin Q.N)).toEmbedding).toRingHom.comp
      ((substAlgHom hs).toRingHom.comp (doubleExpansionHom P.τ.toRingHom Q.τ.toRingHom))
  have hΦ2 : ∀ f, Φ2 f = rename (Equiv.sumComm (Fin P.N) (Fin Q.N)).toEmbedding
      (subst sb (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.compExpansion P.τ Q.τ f)) := by
    intro f
    simp only [Φ2, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, substAlgHom_apply]
    exact congrArg _ (congrArg _ (compExpansion_eq_doubleExpansionHom _ _ f).symm)
  have hΦ1 : ∀ f, Φ1 f = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.compExpansion Q.τ P.τ f := fun f => (compExpansion_eq_doubleExpansionHom _ _ f).symm
  have iff : ∀ f, ((fun d => Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.compExpansion Q.τ P.τ f (Finsupp.equivMapDomain (Equiv.sumComm _ _) d)) =
      subst sb (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.compExpansion P.τ Q.τ f)) ↔ Φ1 f = Φ2 f := by
    intro f
    constructor
    · intro E
      ext x
      have hx : x = Finsupp.equivMapDomain (Equiv.sumComm (Fin P.N) (Fin Q.N))
          (Finsupp.equivMapDomain (Equiv.sumComm (Fin Q.N) (Fin P.N)) x) := (equivMapDomain_sumComm_equivMapDomain_sumComm x).symm
      rw [hx, hΦ2, coeff_rename_sumComm, hΦ1]
      exact congrFun E _
    · intro E
      funext d
      have := congrArg (coeff (Finsupp.equivMapDomain (Equiv.sumComm (Fin P.N) (Fin Q.N)) d)) E
      rw [hΦ2, coeff_rename_sumComm, hΦ1] at this
      exact this
  have key : Φ1 = Φ2 := by
    refine AdditiveFormalGroupLaw.ringHom_ext_of_pBasis p t ht Φ1 Φ2 ?_ ?_
    · intro f
      rw [constantCoeff_doubleExpansionHom _ _ Q.id0 P.id0]
      simp only [Φ2, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, substAlgHom_apply]
      rw [constantCoeff_rename, constantCoeff_subst_of_constantCoeff_eq_zero sb hsb0]
      exact (constantCoeff_doubleExpansionHom _ _ P.id0 Q.id0 f).symm
    · intro b
      exact (iff (t b)).1 (hbas b)
  intro f
  exact (iff f).2 (by rw [key])

end

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.PresentationCommutation

end

section
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.PresentationCommutation
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations

section
variable {k L : Type u} [Field k] [Field L] [Algebra k L]

theorem coeff_flatten_C {σ σ' : Type} [DecidableEq σ'] (F : MvPowerSeries σ L) (d : (σ ⊕ σ') →₀ ℕ) :
    coeff d (AdditiveFormalGroupLaw.flatten (C F : MvPowerSeries σ' (MvPowerSeries σ L))) =
      if (Finsupp.sumFinsuppEquivProdFinsupp d).2 = 0 then coeff (Finsupp.sumFinsuppEquivProdFinsupp d).1 F
      else 0 := by
  rw [AdditiveFormalGroupLaw.coeff_flatten, coeff_C]
  show (coeff (Finsupp.sumFinsuppEquivProdFinsupp d).1) (if (Finsupp.sumFinsuppEquivProdFinsupp d).2 = 0 then F else 0) = _
  split_ifs <;> simp

theorem eq_of_sumFinsuppEquivProdFinsupp_eq {σ σ' : Type} {d d' : (σ ⊕ σ') →₀ ℕ}
    (h1 : (Finsupp.sumFinsuppEquivProdFinsupp d).1 = (Finsupp.sumFinsuppEquivProdFinsupp d').1)
    (h2 : (Finsupp.sumFinsuppEquivProdFinsupp d).2 = (Finsupp.sumFinsuppEquivProdFinsupp d').2) : d = d' :=
  Finsupp.sumFinsuppEquivProdFinsupp.injective (Prod.ext h1 h2)

theorem flatten_C_eq_subst {σ σ' : Type} [Finite σ] (F : MvPowerSeries σ L) :
    AdditiveFormalGroupLaw.flatten (C F : MvPowerSeries σ' (MvPowerSeries σ L)) = subst (fun i => X (Sum.inl i)) F := by
  classical
  have hr : subst (fun i => (X (Sum.inl i) : MvPowerSeries (σ ⊕ σ') L)) F =
      rename (Function.Embedding.inl : σ ↪ σ ⊕ σ') F := by
    rw [rename_eq_subst]; rfl
  rw [hr]
  ext d
  rw [coeff_flatten_C]
  split_ifs with h2
  · have hd : d = Finsupp.embDomain (Function.Embedding.inl : σ ↪ σ ⊕ σ')
        (Finsupp.sumFinsuppEquivProdFinsupp d).1 := by
      refine eq_of_sumFinsuppEquivProdFinsupp_eq ?_ ?_
      · ext i
        rw [Finsupp.fst_sumFinsuppEquivProdFinsupp (Finsupp.embDomain _ _)]
        exact (Finsupp.embDomain_apply_self (Function.Embedding.inl : σ ↪ σ ⊕ σ')
          (Finsupp.sumFinsuppEquivProdFinsupp d).1 i).symm
      · rw [h2]; ext j
        rw [Finsupp.snd_sumFinsuppEquivProdFinsupp, Finsupp.embDomain_of_notMem_range]
        · rfl
        · rintro ⟨x, hx⟩; cases hx
    conv_rhs => rw [hd]
    rw [coeff_embDomain_rename]
  · refine (coeff_rename_eq_zero _ _ ?_).symm
    rintro ⟨y, hy⟩
    apply h2
    ext j
    rw [Finsupp.snd_sumFinsuppEquivProdFinsupp, ← hy]
    simp [Finsupp.mapDomain_of_notMem_range]

theorem subst_flatten_C_of_inl_eq_X {σ σ' : Type} [Finite σ] [Finite σ'] (F : MvPowerSeries σ L)
    (sb : σ ⊕ σ' → MvPowerSeries (σ ⊕ σ') L) (hsb : HasSubst sb) (hinl : ∀ i, sb (Sum.inl i) = X (Sum.inl i)) :
    subst sb (AdditiveFormalGroupLaw.flatten (C F : MvPowerSeries σ' (MvPowerSeries σ L))) =
      AdditiveFormalGroupLaw.flatten (C F : MvPowerSeries σ' (MvPowerSeries σ L)) := by
  have hX : HasSubst (fun i : σ => (X (Sum.inl i) : MvPowerSeries (σ ⊕ σ') L)) :=
    hasSubst_of_constantCoeff_zero (fun i => by simp)
  rw [flatten_C_eq_subst, subst_comp_subst_apply hX hsb]
  congr 1
  funext i
  rw [subst_X hsb, hinl]

theorem eq_single_inr_iff {σ σ' : Type} (d : (σ ⊕ σ') →₀ ℕ) (a : σ')
    (h1 : (Finsupp.sumFinsuppEquivProdFinsupp d).1 = 0) :
    d = Finsupp.single (Sum.inr a) 1 ↔ (Finsupp.sumFinsuppEquivProdFinsupp d).2 = Finsupp.single a 1 := by
  classical
  constructor
  · rintro rfl; ext j; simp [Finsupp.single_apply]
  · intro h2
    refine eq_of_sumFinsuppEquivProdFinsupp_eq ?_ ?_
    · rw [h1]; ext i; simp
    · rw [h2]; ext j; simp [Finsupp.single_apply]

theorem presentationsCommute_of_fixes_of_moves_by_mul (p : ℕ) [Fact p.Prime] [CharP L p] (R : Subalgebra k L) (P Q : LocalPresentation k L) (lam : L)
    (hl0 : lam ≠ 0) (τ : Fin Q.N → L) (hb : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Fin.snoc τ lam : Fin (Q.N + 1) → L))
    (hτ : ∀ a, Q.τ (τ a) = C (τ a) + C lam * X a) (hlQ : Q.τ lam = C lam) (hlP : P.τ lam = C lam)
    (hmv : ∀ a (d₁ : Fin P.N →₀ ℕ) (d₂ : Fin Q.N →₀ ℕ), d₂ ≠ 0 →
      ∃ r ∈ R, coeff d₂ (Q.τ (coeff d₁ (P.τ (τ a)))) = lam * r) :
    PresentationsCommute R P Q := by
  classical
  set LHS : L → MvPowerSeries (Fin P.N ⊕ Fin Q.N) L :=
    fun f d => Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.compExpansion Q.τ P.τ f (Finsupp.equivMapDomain (Equiv.sumComm _ _) d) with hLHS
  have hLd : ∀ f d, coeff d (LHS f) = coeff (Finsupp.sumFinsuppEquivProdFinsupp d).2
      (Q.τ (coeff (Finsupp.sumFinsuppEquivProdFinsupp d).1 (P.τ f))) := by
    intro f d
    show Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.compExpansion Q.τ P.τ f (Finsupp.equivMapDomain (Equiv.sumComm _ _) d) = _
    simp only [Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.compExpansion, sumFinsuppEquivProdFinsupp_equivMapDomain_sumComm]
  set E : Fin Q.N → MvPowerSeries (Fin P.N ⊕ Fin Q.N) L :=
    fun a => AdditiveFormalGroupLaw.flatten (C (P.τ (τ a)) : MvPowerSeries (Fin Q.N) (MvPowerSeries (Fin P.N) L)) with hE
  set g : Fin Q.N → MvPowerSeries (Fin P.N ⊕ Fin Q.N) L := fun a => C lam⁻¹ * (LHS (τ a) - E a) with hg
  have hgd : ∀ a d, coeff d (g a) = lam⁻¹ * (coeff (Finsupp.sumFinsuppEquivProdFinsupp d).2
      (Q.τ (coeff (Finsupp.sumFinsuppEquivProdFinsupp d).1 (P.τ (τ a)))) -
      (if (Finsupp.sumFinsuppEquivProdFinsupp d).2 = 0 then
        coeff (Finsupp.sumFinsuppEquivProdFinsupp d).1 (P.τ (τ a)) else 0)) := by
    intro a d
    rw [hg]; dsimp only
    rw [coeff_C_mul, map_sub, hLd, hE]
    dsimp only
    simp only [coeff_flatten_C]
  have hg2 : ∀ a (d : (Fin P.N ⊕ Fin Q.N) →₀ ℕ), (Finsupp.sumFinsuppEquivProdFinsupp d).2 = 0 →
      coeff d (g a) = 0 := by
    intro a d h2
    rw [hgd, if_pos h2, h2, coeff_zero_eq_constantCoeff_apply, Q.id0, sub_self, mul_zero]
  have hgR : ∀ a, HasCoeffsIn (R : Set L) (g a) := by
    intro a d
    by_cases h2 : (Finsupp.sumFinsuppEquivProdFinsupp d).2 = 0
    · rw [hg2 a d h2]; exact R.zero_mem
    · rw [hgd, if_neg h2, sub_zero]
      obtain ⟨r, hr, e⟩ := hmv a _ _ h2
      rw [e, ← mul_assoc, inv_mul_cancel₀ hl0, one_mul]; exact hr
  have hg1 : ∀ a (d : (Fin P.N ⊕ Fin Q.N) →₀ ℕ), (Finsupp.sumFinsuppEquivProdFinsupp d).1 = 0 →
      coeff d (g a) = coeff d (X (Sum.inr a)) := by
    intro a d h1
    rw [hgd, h1, coeff_zero_eq_constantCoeff_apply, P.id0, hτ, map_add, coeff_C, coeff_C_mul, coeff_X,
      coeff_X]
    simp only [eq_single_inr_iff d a h1]
    by_cases h2 : (Finsupp.sumFinsuppEquivProdFinsupp d).2 = 0
    · have h3 : ¬ (Finsupp.sumFinsuppEquivProdFinsupp d).2 = Finsupp.single a 1 := by
        rw [h2]; exact (Finsupp.single_ne_zero.2 one_ne_zero).symm
      simp only [h2, if_true]
      rw [add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ hl0, one_mul]
    · by_cases h3 : (Finsupp.sumFinsuppEquivProdFinsupp d).2 = Finsupp.single a 1
      · simp only [h3, if_true, mul_one]
        rw [add_sub_cancel_left, inv_mul_cancel₀ hl0]
      · simp only [h2, h3, if_false, zero_add, sub_zero, mul_zero]
  have hsb0 : ∀ s, constantCoeff ((Sum.elim (fun i => X (Sum.inl i)) g : Fin P.N ⊕ Fin Q.N → _) s) = 0 := by
    rintro (i | i)
    · simp
    · simp only [Sum.elim_inr]; rw [← coeff_zero_eq_constantCoeff_apply]; exact hg2 i 0 (by simp)
  have hs : HasSubst (Sum.elim (fun i => X (Sum.inl i)) g : Fin P.N ⊕ Fin Q.N → MvPowerSeries _ L) :=
    hasSubst_of_constantCoeff_zero hsb0
  have hdblP : ∀ f, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.compExpansion P.τ Q.τ f = AdditiveFormalGroupLaw.flatten (MvPowerSeries.map P.τ.toRingHom (Q.τ f)) :=
    fun f => compExpansion_eq_doubleExpansionHom P.τ.toRingHom Q.τ.toRingHom f
  refine presentationsCommute_of_identities_on_isPBasis p R P Q (Fin.snoc τ lam : Fin (Q.N + 1) → L) hb g
    (fun a => ⟨hgR a, hg1 a⟩) hg2 ?_
  intro b
  refine Fin.lastCases ?_ (fun a => ?_) b
  · rw [Fin.snoc_last]
    have h1 : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.compExpansion P.τ Q.τ lam = C lam := by
      rw [hdblP, hlQ, MvPowerSeries.map_C]
      change AdditiveFormalGroupLaw.flatten (C (P.τ lam)) = _
      rw [hlP, AdditiveFormalGroupLaw.flatten_C_C]
    rw [h1, subst_C]
    ext d
    show coeff d (LHS lam) = coeff d (C lam)
    have hz : Finsupp.sumFinsuppEquivProdFinsupp (0 : (Fin P.N ⊕ Fin Q.N) →₀ ℕ) = (0, 0) :=
      Prod.ext (by ext; simp) (by ext; simp)
    rw [hLd, hlP, coeff_C]
    by_cases h1' : (Finsupp.sumFinsuppEquivProdFinsupp d).1 = 0
    · rw [if_pos h1', hlQ, coeff_C, coeff_C]
      have hiff : d = 0 ↔ (Finsupp.sumFinsuppEquivProdFinsupp d).2 = 0 := by
        constructor
        · rintro rfl; rw [hz]
        · intro h2; exact eq_of_sumFinsuppEquivProdFinsupp_eq (by rw [h1', hz]) (by rw [h2, hz])
      simp only [hiff]
    · have h0 : d ≠ 0 := by rintro rfl; exact h1' (by rw [hz])
      rw [if_neg h1', map_zero, map_zero, coeff_C, if_neg h0]
  · rw [Fin.snoc_castSucc]
    have h1 : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.compExpansion P.τ Q.τ (τ a) = E a + C lam * X (Sum.inr a) := by
      rw [hdblP, hτ, map_add, map_mul, MvPowerSeries.map_C, MvPowerSeries.map_C, MvPowerSeries.map_X]
      change AdditiveFormalGroupLaw.flatten (C (P.τ (τ a)) + C (P.τ lam) * X a) = _
      rw [hlP, ← AdditiveFormalGroupLaw.flattenHom_apply, map_add, map_mul, AdditiveFormalGroupLaw.flattenHom_apply, AdditiveFormalGroupLaw.flattenHom_apply,
        AdditiveFormalGroupLaw.flattenHom_apply, AdditiveFormalGroupLaw.flatten_C_C, AdditiveFormalGroupLaw.flatten_X]
    rw [h1, subst_add hs, subst_mul hs, subst_C, subst_X hs, Sum.elim_inr]
    rw [show subst (Sum.elim (fun i => X (Sum.inl i)) g) (E a) = E a from
      subst_flatten_C_of_inl_eq_X _ _ hs (fun i => rfl)]
    change LHS (τ a) = _
    rw [hg]; dsimp only
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hl0, map_one, one_mul]
    ring

end

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.PresentationCommutation

end

section
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.PresentationCommutation
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations

section
variable {k L : Type u} [Field k] [Field L] [Algebra k L]

theorem hasCoeffsIn_one (R : Subalgebra k L) {σ : Type} : HasCoeffsIn (R : Set L) (1 : MvPowerSeries σ L) := by
  classical
  intro d; rw [coeff_one]; split_ifs
  · exact R.one_mem
  · exact R.zero_mem

theorem hasCoeffsIn_X (R : Subalgebra k L) {σ : Type} [DecidableEq σ] (i : σ) : HasCoeffsIn (R : Set L) (X i : MvPowerSeries σ L) := by
  classical
  intro d; rw [coeff_X]; split_ifs
  · exact R.one_mem
  · exact R.zero_mem

theorem hasCoeffsIn_add (R : Subalgebra k L) {σ : Type} {F G : MvPowerSeries σ L} (hF : HasCoeffsIn (R : Set L) F)
    (hG : HasCoeffsIn (R : Set L) G) : HasCoeffsIn (R : Set L) (F + G) := fun d => by
  rw [map_add]; exact R.add_mem (hF d) (hG d)

theorem hasCoeffsIn_mul (R : Subalgebra k L) {σ : Type} {F G : MvPowerSeries σ L} (hF : HasCoeffsIn (R : Set L) F)
    (hG : HasCoeffsIn (R : Set L) G) : HasCoeffsIn (R : Set L) (F * G) := fun d => by
  classical
  rw [coeff_mul]; exact Subalgebra.sum_mem _ fun x _ => R.mul_mem (hF _) (hG _)

theorem hasCoeffsIn_pow (R : Subalgebra k L) {σ : Type} {F : MvPowerSeries σ L} (hF : HasCoeffsIn (R : Set L) F) (n : ℕ) :
    HasCoeffsIn (R : Set L) (F ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact hasCoeffsIn_one R
  | succ n ih => rw [pow_succ]; exact hasCoeffsIn_mul R ih hF

theorem hasCoeffsIn_prod (R : Subalgebra k L) {σ ι : Type} (s : Finset ι) (F : ι → MvPowerSeries σ L)
    (hF : ∀ i, HasCoeffsIn (R : Set L) (F i)) : HasCoeffsIn (R : Set L) (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact hasCoeffsIn_one R
  | insert a s ha ih => rw [Finset.prod_insert ha]; exact hasCoeffsIn_mul R (hF a) ih

theorem hasCoeffsIn_inv (R : Subalgebra k L) {σ : Type} (V : MvPowerSeries σ L) (hV : HasCoeffsIn (R : Set L) V)
    (h1 : constantCoeff V = 1) : HasCoeffsIn (R : Set L) V⁻¹ := by
  let VR : MvPowerSeries σ R := fun d => ⟨coeff d V, hV d⟩
  have hc : constantCoeff VR = ((1 : Rˣ) : R) := by
    apply Subtype.ext
    show coeff 0 V = 1
    rw [coeff_zero_eq_constantCoeff_apply, h1]
  let W : MvPowerSeries σ L := MvPowerSeries.map (R.val : R →+* L) (invOfUnit VR 1)
  have hVR : MvPowerSeries.map (R.val : R →+* L) VR = V := by ext d; rfl
  have hVW : V * W = 1 := by
    rw [← hVR, ← map_mul, mul_invOfUnit VR 1 hc, map_one]
  have hW : W = V⁻¹ := by
    have h0 : constantCoeff V ≠ 0 := by rw [h1]; exact one_ne_zero
    calc W = (V⁻¹ * V) * W := by rw [MvPowerSeries.inv_mul_cancel V h0, one_mul]
      _ = V⁻¹ := by rw [mul_assoc, hVW, mul_one]
  rw [← hW]
  intro d
  rw [coeff_map]
  exact (coeff d (invOfUnit VR 1)).2

theorem hasCoeffsIn_flatten_C (R : Subalgebra k L) {σ σ' : Type} [DecidableEq σ'] (F : MvPowerSeries σ L)
    (hF : HasCoeffsIn (R : Set L) F) :
    HasCoeffsIn (R : Set L) (AdditiveFormalGroupLaw.flatten (C F : MvPowerSeries σ' (MvPowerSeries σ L))) := by
  intro d; rw [coeff_flatten_C]; split_ifs
  · exact hF _
  · exact R.zero_mem

theorem compExpansion_sumComm_eq_rename_doubleExpansionHom {σ₁ σ₂ : Type} (τ₁ : L →+* MvPowerSeries σ₁ L) (τ₂ : L →+* MvPowerSeries σ₂ L) (f : L) :
    (fun d => Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.compExpansion τ₁ τ₂ f (Finsupp.equivMapDomain (Equiv.sumComm σ₂ σ₁) d) :
      MvPowerSeries (σ₂ ⊕ σ₁) L) = rename (Equiv.sumComm σ₁ σ₂).toEmbedding (doubleExpansionHom τ₁ τ₂ f) := by
  ext d
  have e := coeff_rename_sumComm (σ₁ := σ₁) (σ₂ := σ₂) (doubleExpansionHom τ₁ τ₂ f) (Finsupp.equivMapDomain (Equiv.sumComm σ₂ σ₁) d)
  rw [equivMapDomain_sumComm_equivMapDomain_sumComm] at e
  show coeff (Finsupp.equivMapDomain (Equiv.sumComm σ₂ σ₁) d) (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.compExpansion τ₁ τ₂ f) =
    coeff d (rename (Equiv.sumComm σ₁ σ₂).toEmbedding (doubleExpansionHom τ₁ τ₂ f))
  rw [e, compExpansion_eq_doubleExpansionHom]

end

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.PresentationCommutation

end

section
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.PresentationCommutation
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations

section
variable {k L : Type u} [Field k] [Field L] [Algebra k L]

theorem map_prod_one_add_X_pow {σ : Type} [Fintype σ] {T : Type*} [CommRing T] (φ : MvPowerSeries σ L →+* T) (n : σ → ℕ) :
    φ (∏ i, (1 + X i) ^ n i) = ∏ i, (1 + φ (X i)) ^ n i := by
  simp only [map_prod, map_pow, map_add, map_one]

theorem constantCoeff_prod_one_add_X_pow {σ : Type} [Fintype σ] (n : σ → ℕ) :
    constantCoeff (∏ i, (1 + X i) ^ n i : MvPowerSeries σ L) = 1 := by
  simp [map_prod, map_pow, map_add]

theorem hasCoeffsIn_prod_one_add_X_pow (R : Subalgebra k L) {σ : Type} [Fintype σ] [DecidableEq σ] (n : σ → ℕ) :
    HasCoeffsIn (R : Set L) (∏ i, (1 + X i) ^ n i : MvPowerSeries σ L) :=
  hasCoeffsIn_prod R _ _ fun i => hasCoeffsIn_pow R (hasCoeffsIn_add R (hasCoeffsIn_one R) (hasCoeffsIn_X R i)) _

theorem coeff_X_inr_mul_flatten_C {σ σ' : Type} [DecidableEq σ] [DecidableEq σ'] (a : σ') (W : MvPowerSeries σ L)
    (hW : constantCoeff W = 1) (d : (σ ⊕ σ') →₀ ℕ) :
    coeff d (X (Sum.inr a) * AdditiveFormalGroupLaw.flatten (C W : MvPowerSeries σ' (MvPowerSeries σ L))) =
      if Finsupp.single (Sum.inr a) 1 ≤ d then
        (if (Finsupp.sumFinsuppEquivProdFinsupp (d - Finsupp.single (Sum.inr a) 1)).2 = 0 then
          coeff (Finsupp.sumFinsuppEquivProdFinsupp (d - Finsupp.single (Sum.inr a) 1)).1 W else 0)
      else 0 := by
  rw [X_def, coeff_monomial_mul, one_mul]
  by_cases h1 : Finsupp.single (Sum.inr a) 1 ≤ d
  · rw [if_pos h1, if_pos h1, coeff_flatten_C]
  · rw [if_neg h1, if_neg h1]

theorem presentationsCommute_of_isTorusPresentation (p : ℕ) [Fact p.Prime] [CharP L p] (R : Subalgebra k L) {j : ℕ} (G : TorusGrading k L j)
    (P Q : LocalPresentation k L) (hP : IsTorusPresentation G P) (lam : L) (hl0 : lam ≠ 0) (τ : Fin Q.N → L)
    (hb : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Fin.snoc τ lam : Fin (Q.N + 1) → L))
    (hτ : ∀ a, Q.τ (τ a) = C (τ a) + C lam * X a) (hlQ : Q.τ lam = C lam)
    (hwτ : ∀ a, ∃ w, τ a ∈ G.pc w) (hwl : ∃ w, lam ∈ G.pc w) : PresentationsCommute R P Q := by
  classical
  obtain ⟨-, -, h, htor⟩ := hP
  choose wτ hwτ using hwτ
  obtain ⟨wl, hwl⟩ := hwl
  set Wp : (Fin j → ℤ) → MvPowerSeries (Fin P.N) L :=
    fun w => ∏ i : Fin P.N, (1 + X i) ^ (w (Fin.cast h i)).toNat with hWp
  set Wm : (Fin j → ℤ) → MvPowerSeries (Fin P.N) L :=
    fun w => ∏ i : Fin P.N, (1 + X i) ^ (-w (Fin.cast h i)).toNat with hWm
  have htw : ∀ w f, f ∈ G.pc w → P.τ f * Wm w = C f * Wp w := fun w f hf => htor w f hf
  let ιP : MvPowerSeries (Fin P.N) L →+* MvPowerSeries (Fin P.N ⊕ Fin Q.N) L :=
    (AdditiveFormalGroupLaw.flattenHom (Fin P.N) (Fin Q.N) L).comp C
  have hιP : ∀ F, ιP F = AdditiveFormalGroupLaw.flatten (C F : MvPowerSeries (Fin Q.N) (MvPowerSeries (Fin P.N) L)) :=
    fun F => rfl
  have hιC : ∀ c : L, ιP (C c) = C c := fun c => AdditiveFormalGroupLaw.flatten_C_C c
  have hιX : ∀ i, ιP (X i) = X (Sum.inl i) := fun i => AdditiveFormalGroupLaw.flatten_C_X i
  let Ψ : MvPowerSeries (Fin P.N) L →+* MvPowerSeries (Fin P.N ⊕ Fin Q.N) L :=
    (rename (Equiv.sumComm (Fin Q.N) (Fin P.N)).toEmbedding).toRingHom.comp
      ((AdditiveFormalGroupLaw.flattenHom (Fin Q.N) (Fin P.N) L).comp (MvPowerSeries.map Q.τ.toRingHom))
  have hΨX : ∀ i, Ψ (X i) = X (Sum.inl i) := by
    intro i
    simp only [Ψ, RingHom.comp_apply, MvPowerSeries.map_X, AdditiveFormalGroupLaw.flattenHom_apply, AdditiveFormalGroupLaw.flatten_X,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X]
    try rfl
  have hΨC : ∀ c : L, Ψ (C c) = rename (Equiv.sumComm (Fin Q.N) (Fin P.N)).toEmbedding
      (AdditiveFormalGroupLaw.flatten (C (Q.τ c) : MvPowerSeries (Fin P.N) (MvPowerSeries (Fin Q.N) L))) := by
    intro c
    simp only [Ψ, RingHom.comp_apply, MvPowerSeries.map_C, AdditiveFormalGroupLaw.flattenHom_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
    try rfl
  have hΨl : Ψ (C lam) = C lam := by
    rw [hΨC, hlQ, AdditiveFormalGroupLaw.flatten_C_C, rename_C]
  have hΨt : ∀ a, Ψ (C (τ a)) = C (τ a) + C lam * X (Sum.inr a) := by
    intro a
    rw [hΨC, hτ, map_add, map_mul, ← AdditiveFormalGroupLaw.flattenHom_apply, map_add, map_mul, AdditiveFormalGroupLaw.flattenHom_apply,
      AdditiveFormalGroupLaw.flattenHom_apply, AdditiveFormalGroupLaw.flattenHom_apply, AdditiveFormalGroupLaw.flatten_C_C, AdditiveFormalGroupLaw.flatten_C_C, AdditiveFormalGroupLaw.flatten_C_X,
      map_add, map_mul, rename_C, rename_C, rename_X]
    try rfl
  have hΨW : ∀ n : Fin P.N → ℕ, Ψ (∏ i, (1 + X i) ^ n i) = ιP (∏ i, (1 + X i) ^ n i) := by
    intro n
    rw [map_prod_one_add_X_pow Ψ, map_prod_one_add_X_pow ιP]
    simp only [hΨX, hιX]
  have hne : ∀ n : Fin P.N → ℕ, ιP (∏ i, (1 + X i) ^ n i) ≠ 0 := by
    intro n h0
    have := congrArg constantCoeff h0
    rw [hιP, AdditiveFormalGroupLaw.constantCoeff_flatten, constantCoeff_C, constantCoeff_prod_one_add_X_pow, map_zero] at this
    exact one_ne_zero this
  have hlhs : ∀ f, (fun d => Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.compExpansion Q.τ P.τ f
      (Finsupp.equivMapDomain (Equiv.sumComm (Fin P.N) (Fin Q.N)) d) : MvPowerSeries (Fin P.N ⊕ Fin Q.N) L) =
      Ψ (P.τ f) := fun f => compExpansion_sumComm_eq_rename_doubleExpansionHom Q.τ.toRingHom P.τ.toRingHom f
  have hdbl : ∀ f, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.compExpansion P.τ Q.τ f =
      AdditiveFormalGroupLaw.flatten (MvPowerSeries.map P.τ.toRingHom (Q.τ f)) := fun f => compExpansion_eq_doubleExpansionHom P.τ.toRingHom Q.τ.toRingHom f
  set U : Fin Q.N → MvPowerSeries (Fin P.N) L := fun a => Wp (wτ a) * Wm wl with hU
  set V : Fin Q.N → MvPowerSeries (Fin P.N) L := fun a => Wp wl * Wm (wτ a) with hV
  have hV1 : ∀ a, constantCoeff (V a) = 1 := fun a => by
    rw [hV]; dsimp only; rw [map_mul, hWp, hWm]; dsimp only; rw [constantCoeff_prod_one_add_X_pow, constantCoeff_prod_one_add_X_pow, one_mul]
  have hU1 : ∀ a, constantCoeff (U a) = 1 := fun a => by
    rw [hU]; dsimp only; rw [map_mul, hWp, hWm]; dsimp only; rw [constantCoeff_prod_one_add_X_pow, constantCoeff_prod_one_add_X_pow, one_mul]
  set g : Fin Q.N → MvPowerSeries (Fin P.N ⊕ Fin Q.N) L := fun a => X (Sum.inr a) * ιP (U a * (V a)⁻¹) with hg
  have hW1 : ∀ a, constantCoeff (U a * (V a)⁻¹) = 1 := fun a => by
    rw [map_mul, MvPowerSeries.constantCoeff_inv, hU1, hV1, inv_one, one_mul]
  have hgR : ∀ a, HasCoeffsIn (R : Set L) (g a) := by
    intro a
    refine hasCoeffsIn_mul R (hasCoeffsIn_X R _) (hasCoeffsIn_flatten_C R _ (hasCoeffsIn_mul R ?_ (hasCoeffsIn_inv R _ ?_ (hV1 a))))
    · exact hasCoeffsIn_mul R (hasCoeffsIn_prod_one_add_X_pow R _) (hasCoeffsIn_prod_one_add_X_pow R _)
    · exact hasCoeffsIn_mul R (hasCoeffsIn_prod_one_add_X_pow R _) (hasCoeffsIn_prod_one_add_X_pow R _)
  have hg2 : ∀ a (d : (Fin P.N ⊕ Fin Q.N) →₀ ℕ), (Finsupp.sumFinsuppEquivProdFinsupp d).2 = 0 →
      coeff d (g a) = 0 := by
    intro a d h2
    rw [hg]; dsimp only
    rw [hιP, coeff_X_inr_mul_flatten_C a _ (hW1 a), if_neg]
    intro hle
    have h1 := hle (Sum.inr a)
    have h3 : d (Sum.inr a) = 0 := by
      have := congrArg (fun e => e a) h2
      simpa [Finsupp.snd_sumFinsuppEquivProdFinsupp] using this
    simp [h3] at h1
  have hg1 : ∀ a (d : (Fin P.N ⊕ Fin Q.N) →₀ ℕ), (Finsupp.sumFinsuppEquivProdFinsupp d).1 = 0 →
      coeff d (g a) = coeff d (X (Sum.inr a)) := by
    intro a d h1
    rw [hg]; dsimp only
    rw [hιP, coeff_X_inr_mul_flatten_C a _ (hW1 a), coeff_X]
    have hinl : ∀ i, d (Sum.inl i) = 0 := fun i => by
      have := congrArg (fun e => e i) h1
      simpa [Finsupp.fst_sumFinsuppEquivProdFinsupp] using this
    by_cases hle : Finsupp.single (Sum.inr a) 1 ≤ d
    · rw [if_pos hle]
      have he1 : (Finsupp.sumFinsuppEquivProdFinsupp (d - Finsupp.single (Sum.inr a) 1)).1 = 0 := by
        ext i; simp [Finsupp.fst_sumFinsuppEquivProdFinsupp, hinl]
      rw [he1, coeff_zero_eq_constantCoeff_apply, hW1]
      by_cases hd : d = Finsupp.single (Sum.inr a) 1
      · rw [if_pos hd, if_pos]
        rw [hd, tsub_self]; ext j; simp
      · rw [if_neg hd, if_neg]
        intro h2
        apply hd
        have hz : d - Finsupp.single (Sum.inr a) 1 = 0 := eq_of_sumFinsuppEquivProdFinsupp_eq (by rw [he1]; ext; simp)
          (by rw [h2]; ext; simp)
        have := tsub_add_cancel_of_le hle
        rw [hz, zero_add] at this
        exact this.symm
    · rw [if_neg hle, if_neg]
      rintro rfl; exact hle le_rfl
  have hsb0 : ∀ s, constantCoeff ((Sum.elim (fun i => X (Sum.inl i)) g : Fin P.N ⊕ Fin Q.N → _) s) = 0 := by
    rintro (i | i)
    · simp
    · simp only [Sum.elim_inr]; rw [← coeff_zero_eq_constantCoeff_apply]; exact hg2 i 0 (by simp)
  have hs : HasSubst (Sum.elim (fun i => X (Sum.inl i)) g : Fin P.N ⊕ Fin Q.N → MvPowerSeries _ L) :=
    hasSubst_of_constantCoeff_zero hsb0
  refine presentationsCommute_of_identities_on_isPBasis p R P Q (Fin.snoc τ lam : Fin (Q.N + 1) → L) hb g
    (fun a => ⟨hgR a, hg1 a⟩) hg2 ?_
  intro b
  refine Fin.lastCases ?_ (fun a => ?_) b
  · rw [Fin.snoc_last, hlhs, hdbl, hlQ, MvPowerSeries.map_C]
    change Ψ (P.τ lam) = subst _ (ιP (P.τ lam))
    rw [show subst (Sum.elim (fun i => X (Sum.inl i)) g) (ιP (P.τ lam)) = ιP (P.τ lam) from
      subst_flatten_C_of_inl_eq_X _ _ hs (fun i => rfl)]
    refine mul_right_cancel₀ (hne (fun i => (-wl (Fin.cast h i)).toNat)) ?_
    have eL : Ψ (P.τ lam) * ιP (Wm wl) = C lam * ιP (Wp wl) := by
      calc Ψ (P.τ lam) * ιP (Wm wl) = Ψ (P.τ lam) * Ψ (Wm wl) := by rw [hWm]; dsimp only; rw [hΨW]
        _ = Ψ (P.τ lam * Wm wl) := (map_mul Ψ _ _).symm
        _ = Ψ (C lam * Wp wl) := by rw [htw wl lam hwl]
        _ = C lam * ιP (Wp wl) := by rw [map_mul, hΨl, hWp]; dsimp only; rw [hΨW]
    have eR : ιP (P.τ lam) * ιP (Wm wl) = C lam * ιP (Wp wl) := by
      rw [← map_mul, htw _ _ hwl, map_mul, hιC]
    exact eL.trans eR.symm
  · rw [Fin.snoc_castSucc, hlhs, hdbl, hτ, map_add, map_mul, MvPowerSeries.map_C, MvPowerSeries.map_C,
      MvPowerSeries.map_X, AdditiveFormalGroupLaw.flatten_add, AdditiveFormalGroupLaw.flatten_mul, AdditiveFormalGroupLaw.flatten_X]
    change Ψ (P.τ (τ a)) = subst _ (ιP (P.τ (τ a)) + ιP (P.τ lam) * X (Sum.inr a))
    rw [subst_add hs, subst_mul hs, subst_X hs, Sum.elim_inr,
      show subst (Sum.elim (fun i => X (Sum.inl i)) g) (ιP (P.τ (τ a))) = ιP (P.τ (τ a)) from
        subst_flatten_C_of_inl_eq_X _ _ hs (fun i => rfl),
      show subst (Sum.elim (fun i => X (Sum.inl i)) g) (ιP (P.τ lam)) = ιP (P.τ lam) from
        subst_flatten_C_of_inl_eq_X _ _ hs (fun i => rfl)]
    have e1 : Ψ (P.τ (τ a)) * ιP (Wm (wτ a)) = (C (τ a) + C lam * X (Sum.inr a)) * ιP (Wp (wτ a)) := by
      calc Ψ (P.τ (τ a)) * ιP (Wm (wτ a)) = Ψ (P.τ (τ a)) * Ψ (Wm (wτ a)) := by
            rw [hWm]; dsimp only; rw [hΨW]
        _ = Ψ (P.τ (τ a) * Wm (wτ a)) := (map_mul Ψ _ _).symm
        _ = Ψ (C (τ a) * Wp (wτ a)) := by rw [htw _ _ (hwτ a)]
        _ = (C (τ a) + C lam * X (Sum.inr a)) * ιP (Wp (wτ a)) := by
            rw [map_mul, hΨt, hWp]; dsimp only; rw [hΨW]
    have e2 : ιP (P.τ (τ a)) * ιP (Wm (wτ a)) = C (τ a) * ιP (Wp (wτ a)) := by
      rw [← map_mul, htw _ _ (hwτ a), map_mul, hιC]
    have e3 : ιP (P.τ lam) * ιP (Wm wl) = C lam * ιP (Wp wl) := by
      rw [← map_mul, htw _ _ hwl, map_mul, hιC]
    have hVi : V a * (V a)⁻¹ = 1 := MvPowerSeries.mul_inv_cancel _ (by rw [hV1]; exact one_ne_zero)
    have e4' : ιP (V a) * g a = X (Sum.inr a) * ιP (U a) := by
      rw [hg]; dsimp only
      rw [mul_left_comm, ← map_mul, mul_left_comm, hVi, mul_one]
    have e4 : ιP (Wp wl) * ιP (Wm (wτ a)) * g a = X (Sum.inr a) * ιP (Wp (wτ a)) * ιP (Wm wl) := by
      have hv : ιP (Wp wl) * ιP (Wm (wτ a)) = ιP (V a) := (map_mul ιP _ _).symm
      have hu : ιP (Wp (wτ a)) * ιP (Wm wl) = ιP (U a) := (map_mul ιP _ _).symm
      rw [hv, mul_assoc, hu, e4']
    refine mul_right_cancel₀ (mul_ne_zero (hne (fun i => (-(wτ a) (Fin.cast h i)).toNat))
      (hne (fun i => (-wl (Fin.cast h i)).toNat))) ?_
    change Ψ (P.τ (τ a)) * (ιP (Wm (wτ a)) * ιP (Wm wl)) =
      (ιP (P.τ (τ a)) + ιP (P.τ lam) * g a) * (ιP (Wm (wτ a)) * ιP (Wm wl))
    linear_combination ιP (Wm wl) * e1 - ιP (Wm wl) * e2 - ιP (Wm (wτ a)) * g a * e3 - C lam * e4

end

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.PresentationCommutation

end

section
open MvPowerSeries
namespace Desingularization.LogResolution.PBasisDegree.FirstOrderCoefficient
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
variable {k L : Type u} [Field k] [Field L] [Algebra k L]

theorem charP_ringExpChar_of_one_lt (h : 1 < ringExpChar L) : CharP L (ringExpChar L) := by
  have e : ringExpChar L = ringChar L := by unfold ringExpChar at h ⊢; omega
  rw [e]; exact ringChar.charP L

noncomputable def firstOrderCoeff {σ : Type} (φ : L →+* MvPowerSeries σ L) (s : σ) : L →+ L :=
  (coeff (Finsupp.single s 1)).toAddMonoidHom.comp φ.toAddMonoidHom

theorem firstOrderCoeff_apply {σ : Type} (φ : L →+* MvPowerSeries σ L) (s : σ) (f : L) :
    firstOrderCoeff φ s f = coeff (Finsupp.single s 1) (φ f) := rfl

theorem firstOrderCoeff_mul {σ : Type} (φ : L →+* MvPowerSeries σ L) (h0 : ∀ f, constantCoeff (φ f) = f) (s : σ) (x y : L) :
    firstOrderCoeff φ s (x * y) = x * firstOrderCoeff φ s y + y * firstOrderCoeff φ s x := by
  classical
  simp only [firstOrderCoeff_apply, map_mul, coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
  have e : (Finset.HasAntidiagonal.antidiagonal (1 : ℕ)) = {(0, 1), (1, 0)} := by decide
  rw [e, Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [← coeff_zero_eq_constantCoeff_apply, h0]
  ring

theorem firstOrderCoeff_one {σ : Type} (φ : L →+* MvPowerSeries σ L) (s : σ) : firstOrderCoeff φ s 1 = 0 := by
  classical
  rw [firstOrderCoeff_apply, map_one, coeff_one, if_neg]
  exact Finsupp.single_ne_zero.2 one_ne_zero

theorem firstOrderCoeff_pow_succ {σ : Type} (φ : L →+* MvPowerSeries σ L) (h0 : ∀ f, constantCoeff (φ f) = f) (s : σ) (x : L)
    (n : ℕ) : firstOrderCoeff φ s (x ^ (n + 1)) = ((n + 1 : ℕ) : L) * x ^ n * firstOrderCoeff φ s x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, firstOrderCoeff_mul φ h0, ih]; push_cast; ring

theorem firstOrderCoeff_pow_ringExpChar {σ : Type} (φ : L →+* MvPowerSeries σ L) (h0 : ∀ f, constantCoeff (φ f) = f) (s : σ) (x : L)
    (hp : 1 < ringExpChar L) : firstOrderCoeff φ s (x ^ ringExpChar L) = 0 := by
  have := charP_ringExpChar_of_one_lt hp
  obtain ⟨n, hn⟩ : ∃ n, ringExpChar L = n + 1 := ⟨ringExpChar L - 1, by omega⟩
  rw [hn, firstOrderCoeff_pow_succ φ h0, ← hn, CharP.cast_eq_zero, zero_mul, zero_mul]

theorem isUnitIn_mul {R : Subalgebra k L} {a b : L} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

theorem numMonomials_eq_zero_of_one_mem {π : IdealSheaf k L} {R : Subalgebra k L} (c : LogCoordinates R (π R)) (h1 : (1 : L) ∈ π R) : c.r = 0 := by
  obtain ⟨a₀, ha₀, hgen0, hrad⟩ := c.bdry
  have hmono : ∀ a ∈ c.Q, a ≠ 0 → ((∏ i, c.e i ^ a i : Lˣ) : L) ∈ nonUnitsIn R := by
    intro a ha ha0
    rw [c.maxl]
    exact Submodule.subset_span (Or.inl ⟨a, ha, ha0, rfl⟩)
  have hnot : ∀ a ∈ c.Q, a ≠ 0 → ∀ r ∈ R, r * ((∏ i, c.e i ^ a i : Lˣ) : L) ≠ 1 := by
    intro a ha ha0 r hr he
    have hm := hmono a ha ha0
    apply hm.2
    refine ⟨hm.1, Units.ne_zero _, ?_⟩
    rw [inv_eq_of_mul_eq_one_left he]; exact hr
  have h1r : (1 : L) ∈ radicalIn R (π R) := ⟨R.one_mem, 1, by rw [pow_one]; exact Submodule.subset_span h1⟩
  rw [hrad] at h1r
  obtain ⟨-, n, hn⟩ := h1r
  rw [one_pow] at hn
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hn
  have ha0 : a₀ = 0 := by
    by_contra h
    exact hnot a₀ ha₀ h r r.2 hr
  subst ha0
  have hneg : ∀ a ∈ c.Q, -a ∈ c.Q := by
    intro a ha
    obtain ⟨m, hm⟩ := hgen0 a ha
    simpa using hm
  let H : AddSubgroup (Fin c.r → ℤ) := { c.Q with neg_mem' := fun {x} hx => hneg x hx }
  have htop : (⊤ : AddSubgroup (Fin c.r → ℤ)) ≤ H := by
    rw [← c.gen]; exact (AddSubgroup.closure_le H).2 (fun x hx => hx)
  by_contra hr0
  have hpos : 0 < c.r := Nat.pos_of_ne_zero hr0
  let a : Fin c.r → ℤ := Pi.single ⟨0, hpos⟩ 1
  have haQ : a ∈ c.Q := htop (AddSubgroup.mem_top a)
  have ha0 : a ≠ 0 := by
    intro h; have := congrFun h ⟨0, hpos⟩; simp [a] at this
  have hmQ : -a ∈ c.Q := hneg a haQ
  have hm' := hmono (-a) hmQ (neg_ne_zero.2 ha0)
  apply hnot a haQ ha0 _ hm'.1
  rw [← Units.val_mul, ← Finset.prod_mul_distrib]
  simp [zpow_neg]
end Desingularization.LogResolution.PBasisDegree.FirstOrderCoefficient

end

section
open MvPowerSeries
namespace Desingularization.LogResolution.PBasisDegree.FirstOrderCoefficient
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
variable {k L : Type u} [Field k] [Field L] [Algebra k L]

theorem sumFinsuppEquivProdFinsupp_single_inl {α β : Type} (a : α) :
    Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.single (Sum.inl a : α ⊕ β) 1) = (Finsupp.single a 1, 0) := by
  classical
  refine Prod.ext ?_ ?_ <;> ext x <;>
    simp [Finsupp.single_apply]

theorem sumFinsuppEquivProdFinsupp_single_inr {α β : Type} (b : β) :
    Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.single (Sum.inr b : α ⊕ β) 1) = (0, Finsupp.single b 1) := by
  classical
  refine Prod.ext ?_ ?_ <;> ext x <;>
    simp [Finsupp.single_apply]

theorem sumFinsuppEquivProdFinsupp_zero {α β : Type} :
    Finsupp.sumFinsuppEquivProdFinsupp (0 : α ⊕ β →₀ ℕ) = (0, 0) := by
  refine Prod.ext ?_ ?_ <;> ext x <;> simp [Finsupp.fst_sumFinsuppEquivProdFinsupp, Finsupp.snd_sumFinsuppEquivProdFinsupp]

theorem compExpansion_zero {σ₁ σ₂ : Type} (τ₁ : L → MvPowerSeries σ₁ L) (τ₂ : L → MvPowerSeries σ₂ L) (f : L) :
    compExpansion τ₁ τ₂ f 0 = coeff 0 (τ₁ (coeff 0 (τ₂ f))) := by
  simp only [compExpansion]; rw [sumFinsuppEquivProdFinsupp_zero]

theorem compExpansion_single_inl {σ₁ σ₂ : Type} (τ₁ : L → MvPowerSeries σ₁ L) (τ₂ : L → MvPowerSeries σ₂ L) (f : L) (a : σ₁) :
    compExpansion τ₁ τ₂ f (Finsupp.single (Sum.inl a) 1) = coeff (Finsupp.single a 1) (τ₁ (coeff 0 (τ₂ f))) := by
  simp only [compExpansion]; rw [sumFinsuppEquivProdFinsupp_single_inl]

theorem compExpansion_single_inr {σ₁ σ₂ : Type} (τ₁ : L → MvPowerSeries σ₁ L) (τ₂ : L → MvPowerSeries σ₂ L) (f : L) (b : σ₂) :
    compExpansion τ₁ τ₂ f (Finsupp.single (Sum.inr b) 1) = coeff 0 (τ₁ (coeff (Finsupp.single b 1) (τ₂ f))) := by
  simp only [compExpansion]; rw [sumFinsuppEquivProdFinsupp_single_inr]

theorem coeff_zero_wordExpansion_singleton (N : LocalPresentation k L) (f : L) : coeff 0 ((wordExpansion [N]).τ f) = f := by
  show compExpansion N.τ (fun f => C f) f 0 = f
  rw [compExpansion_zero, coeff_zero_C, coeff_zero_eq_constantCoeff_apply, N.id0]

theorem coeff_single_inl_wordExpansion_pair (tor N : LocalPresentation k L) (s0 : Fin tor.N) (f : L) :
    coeff (Finsupp.single (Sum.inl s0 : Fin tor.N ⊕ (Fin N.N ⊕ Empty)) 1) ((wordExpansion [tor, N]).τ f) =
      coeff (Finsupp.single s0 1) (tor.τ f) := by
  show compExpansion tor.τ (wordExpansion [N]).τ f (Finsupp.single (Sum.inl s0) 1) = _
  rw [compExpansion_single_inl, coeff_zero_wordExpansion_singleton]

theorem coeff_single_inr_wordExpansion_pair (tor N : LocalPresentation k L) (b : Fin N.N) (f : L) :
    coeff (Finsupp.single (Sum.inr (Sum.inl b) : Fin tor.N ⊕ (Fin N.N ⊕ Empty)) 1) ((wordExpansion [tor, N]).τ f) =
      coeff (Finsupp.single b 1) (N.τ f) := by
  refine (compExpansion_single_inr (σ₁ := Fin tor.N) (σ₂ := (wordExpansion [N]).σ) tor.τ (wordExpansion [N]).τ f
    (Sum.inl b : Fin N.N ⊕ (wordExpansion []).σ)).trans ?_
  rw [coeff_zero_eq_constantCoeff_apply, tor.id0]
  refine (compExpansion_single_inl (σ₁ := Fin N.N) (σ₂ := (wordExpansion []).σ) N.τ (fun f => C f) f b).trans ?_
  rw [coeff_zero_C]

theorem add_mem_nonUnitsIn {R : Subalgebra k L} (hloc : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsLocalSubalgebra R) {x y : L} (hx : x ∈ nonUnitsIn R) (hy : y ∈ nonUnitsIn R) :
    x + y ∈ nonUnitsIn R := by
  have : IsLocalRing R := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.AffineChartLocalization.isLocalRing_of_isLocalSubalgebra hloc
  have h1 := (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.RegularMonomialCoordinates.coe_mem_nonUnitsIn_iff R ⟨x, hx.1⟩).1 hx
  have h2 := (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.RegularMonomialCoordinates.coe_mem_nonUnitsIn_iff R ⟨y, hy.1⟩).1 hy
  exact (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.RegularMonomialCoordinates.coe_mem_nonUnitsIn_iff R (⟨x, hx.1⟩ + ⟨y, hy.1⟩)).2 (Ideal.add_mem _ h1 h2)

theorem mul_mem_nonUnitsIn {R : Subalgebra k L} (hloc : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsLocalSubalgebra R) {r x : L} (hr : r ∈ R) (hx : x ∈ nonUnitsIn R) :
    r * x ∈ nonUnitsIn R := by
  have : IsLocalRing R := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.AffineChartLocalization.isLocalRing_of_isLocalSubalgebra hloc
  have h2 := (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.RegularMonomialCoordinates.coe_mem_nonUnitsIn_iff R ⟨x, hx.1⟩).1 hx
  exact (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.RegularMonomialCoordinates.coe_mem_nonUnitsIn_iff R (⟨r, hr⟩ * ⟨x, hx.1⟩)).2 (Ideal.mul_mem_left _ _ h2)

theorem zero_mem_nonUnitsIn (R : Subalgebra k L) : (0 : L) ∈ nonUnitsIn R := ⟨R.zero_mem, fun h => h.2.1 rfl⟩

theorem isLogSubmersive_wordExpansion_of_firstOrderCoeff (π : IdealSheaf k L) (R : Subalgebra k L) (hloc : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsLocalSubalgebra R)
    (N tor : LocalPresentation k L) (τ : Fin N.N → L) (lam : L)
    (hb : ∀ f : L, ∃! a : (Fin (N.N + 1) → Fin (ringExpChar L)) → L,
      f = ∑ I, (∏ i, (Fin.snoc τ lam : Fin (N.N + 1) → L) i ^ (I i : ℕ)) * a I ^ ringExpChar L)
    (hτR : ∀ a, τ a ∈ R) (hlU : IsUnitIn R lam)
    (hτN : ∀ a, N.τ (τ a) = C (τ a) + C lam * X a) (hlN : N.τ lam = C lam)
    (hNR : ∀ f ∈ R, HasCoeffsIn R (N.τ f)) (htR : ∀ f ∈ R, HasCoeffsIn R (tor.τ f))
    (s0 : Fin tor.N) (hE1 : ∀ a, coeff (Finsupp.single s0 1) (tor.τ (τ a)) = 0)
    (hE2 : coeff (Finsupp.single s0 1) (tor.τ lam) = lam)
    (h1 : (1 : L) ∈ π R) (hgood : IsLogRegular π R) :
    IsLogSubmersive π R (wordExpansion [tor, N]) := by
  classical
  obtain ⟨c⟩ := hgood
  have hp : 1 < ringExpChar L := c.dim.1
  have hr : c.r = 0 := numMonomials_eq_zero_of_one_mem c h1
  have hcnt : c.r + c.c + c.d = N.N + 1 := Desingularization.LogResolution.FFiniteRings.PDegree.IsPDegree.unique c.dim ⟨hp, _, hb⟩
  have hcard : Fintype.card (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) = N.N + 1 := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  let ε : (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) ≃ Fin (N.N + 1) := Fintype.equivFinOfCardEq hcard
  let t : Fin (N.N + 1) → L := Fin.snoc τ lam
  let Dl : Fin (N.N + 1) → L →+ L := fun m =>
    Fin.lastCases (motive := fun _ => L →+ L) (firstOrderCoeff tor.τ.toRingHom s0) (fun b => firstOrderCoeff N.τ.toRingHom b) m
  let col : Fin (N.N + 1) → Fin tor.N ⊕ (Fin N.N ⊕ Empty) := fun m =>
    Fin.lastCases (motive := fun _ => Fin tor.N ⊕ (Fin N.N ⊕ Empty)) (Sum.inl s0) (fun b => Sum.inr (Sum.inl b)) m
  have hent : ∀ m f, coeff (Finsupp.single (col m) 1) ((wordExpansion [tor, N]).τ f) = Dl m f := by
    intro m f
    induction m using Fin.lastCases with
    | last => simp only [col, Dl, Fin.lastCases_last]; rw [coeff_single_inl_wordExpansion_pair]; rfl
    | cast b => simp only [col, Dl, Fin.lastCases_castSucc]; rw [coeff_single_inr_wordExpansion_pair]; rfl
  have hDmul : ∀ m x y, Dl m (x * y) = x * Dl m y + y * Dl m x := by
    intro m x y
    induction m using Fin.lastCases with
    | last => simp only [Dl, Fin.lastCases_last]; exact firstOrderCoeff_mul _ tor.id0 _ _ _
    | cast b => simp only [Dl, Fin.lastCases_castSucc]; exact firstOrderCoeff_mul _ N.id0 _ _ _
  have hDone : ∀ m, Dl m 1 = 0 := by
    intro m
    induction m using Fin.lastCases with
    | last => simp only [Dl, Fin.lastCases_last]; exact firstOrderCoeff_one _ _
    | cast b => simp only [Dl, Fin.lastCases_castSucc]; exact firstOrderCoeff_one _ _
  have hDp : ∀ m x, Dl m (x ^ ringExpChar L) = 0 := by
    intro m x
    induction m using Fin.lastCases with
    | last => simp only [Dl, Fin.lastCases_last]; exact firstOrderCoeff_pow_ringExpChar _ tor.id0 _ _ hp
    | cast b => simp only [Dl, Fin.lastCases_castSucc]; exact firstOrderCoeff_pow_ringExpChar _ N.id0 _ _ hp
  have hDR : ∀ m f, f ∈ R → Dl m f ∈ R := by
    intro m f hf
    induction m using Fin.lastCases with
    | last => simp only [Dl, Fin.lastCases_last]; exact htR f hf _
    | cast b => simp only [Dl, Fin.lastCases_castSucc]; exact hNR f hf _
  have hDt : ∀ m m', Dl m (t m') = if m = m' then lam else 0 := by
    intro m m'
    induction m using Fin.lastCases with
    | last =>
      induction m' using Fin.lastCases with
      | last => simp only [Dl, t, Fin.lastCases_last, Fin.snoc_last, if_pos]; exact hE2
      | cast a =>
        simp only [Dl, t, Fin.lastCases_last, Fin.snoc_castSucc]
        rw [if_neg (Fin.castSucc_ne_last a).symm]; exact hE1 a
    | cast b =>
      induction m' using Fin.lastCases with
      | last =>
        simp only [Dl, t, Fin.lastCases_castSucc, Fin.snoc_last]
        rw [if_neg (Fin.castSucc_ne_last b), firstOrderCoeff_apply]
        show coeff _ (N.τ lam) = 0
        rw [hlN, coeff_C, if_neg (Finsupp.single_ne_zero.2 one_ne_zero)]
      | cast a =>
        simp only [Dl, t, Fin.lastCases_castSucc, Fin.snoc_castSucc, Fin.castSucc_inj, firstOrderCoeff_apply]
        show coeff _ (N.τ (τ a)) = _
        rw [hτN, map_add, coeff_C, if_neg (Finsupp.single_ne_zero.2 one_ne_zero), zero_add, coeff_C_mul, coeff_X]
        by_cases hba : b = a
        · subst hba; simp
        · rw [if_neg hba, if_neg, mul_zero]
          intro h; exact hba (Finsupp.single_left_injective one_ne_zero h)
  haveI : IsLocalRing R := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.AffineChartLocalization.isLocalRing_of_isLocalSubalgebra hloc
  have hyN : ∀ i, c.y i ∈ nonUnitsIn R := by
    intro i; rw [c.maxl]; exact Submodule.subset_span (Or.inr ⟨i, rfl⟩)
  let u : (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) → L := Sum.elim (fun i => (c.e i : L)) (Sum.elim c.y c.W)
  have huR : ∀ i, u i ∈ R := by
    rintro (i | i | i)
    · exact absurd i.2 (by omega)
    · exact (hyN i).1
    · exact c.res.1 i
  have key : IsUnitIn R (Matrix.of fun i l => Dl (ε l) (u i)).det := by
    let M' : Matrix (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) R :=
      Matrix.of fun i l => ⟨Dl (ε l) (u i), hDR _ _ (huR i)⟩
    have hdet : ((M'.det : R) : L) = (Matrix.of fun i l => Dl (ε l) (u i)).det := by
      have := RingHom.map_det (R.val : R →+* L) M'
      rw [show ((M'.det : R) : L) = (R.val : R →+* L) M'.det from rfl, this]
      congr 1
    by_contra hU
    have hN : (M'.det : L) ∈ nonUnitsIn R := ⟨M'.det.2, by rw [hdet]; exact hU⟩
    have hres : IsLocalRing.residue R M'.det = 0 :=
      (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.RegularMonomialCoordinates.coe_mem_nonUnitsIn_iff_residue_eq_zero R _).1 hN
    have hdet0 : ((IsLocalRing.residue R).mapMatrix M').det = 0 := by rw [← RingHom.map_det, hres]
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet0
    choose v' hv' using fun l => IsLocalRing.residue_surjective (R := R) (v l)
    obtain ⟨l0, hl0⟩ : ∃ l0, v l0 ≠ 0 := by
      by_contra h; push Not at h; exact hv0 (funext h)
    have hu0 : IsUnitIn R (v' l0 : L) := (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.RegularMonomialCoordinates.isUnitIn_coe_iff_residue_ne_zero R _).2 (by rw [hv']; exact hl0)
    let δ : L →+ L := ∑ l, (v' l : L) • Dl (ε l)
    have hδ : ∀ f, δ f = ∑ l, (v' l : L) * Dl (ε l) f := by
      intro f; simp [δ, smul_eq_mul]
    have hδmul : ∀ x y, δ (x * y) = x * δ y + y * δ x := by
      intro x y
      rw [hδ, hδ, hδ, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hDmul]; ring
    have hδR : ∀ f, f ∈ R → δ f ∈ R := by
      intro f hf; rw [hδ]
      exact Subalgebra.sum_mem _ fun l _ => R.mul_mem (v' l).2 (hDR _ _ hf)
    have hδp : ∀ x, δ (x ^ ringExpChar L) = 0 := by
      intro x; rw [hδ]; simp [hDp]
    have hδone : δ 1 = 0 := by rw [hδ]; simp [hDone]
    have hrow : ∀ i, δ (u i) ∈ nonUnitsIn R := by
      intro i
      have e1 : δ (u i) = ((M'.mulVec v') i : L) := by
        rw [hδ]
        simp only [Matrix.mulVec, dotProduct]
        push_cast
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [mul_comm]; rfl
      have e2 : IsLocalRing.residue R ((M'.mulVec v') i) = 0 := by
        rw [RingHom.map_mulVec]
        have : (IsLocalRing.residue R ∘ v') = v := funext hv'
        rw [this]; exact congrFun hv i
      rw [e1]; exact (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.RegularMonomialCoordinates.coe_mem_nonUnitsIn_iff_residue_eq_zero R _).2 e2
    have hWn : ∀ (i : Fin c.d) (n : ℕ), c.W i ^ n ∈ R ∧ δ (c.W i ^ n) ∈ nonUnitsIn R := by
      intro i n
      induction n with
      | zero => rw [pow_zero, hδone]; exact ⟨R.one_mem, zero_mem_nonUnitsIn R⟩
      | succ n ih =>
        refine ⟨R.pow_mem (c.res.1 i) _, ?_⟩
        rw [pow_succ, hδmul]
        exact add_mem_nonUnitsIn hloc (mul_mem_nonUnitsIn hloc ih.1 (hrow (Sum.inr (Sum.inr i))))
          (mul_mem_nonUnitsIn hloc (c.res.1 i) ih.2)
    have hprod : ∀ (β : Fin c.d → Fin (ringExpChar L)),
        (∏ i, c.W i ^ (β i : ℕ)) ∈ R ∧ δ (∏ i, c.W i ^ (β i : ℕ)) ∈ nonUnitsIn R := by
      intro β
      induction (Finset.univ : Finset (Fin c.d)) using Finset.induction_on with
      | empty => rw [Finset.prod_empty, hδone]; exact ⟨R.one_mem, zero_mem_nonUnitsIn R⟩
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, hδmul]
        refine ⟨R.mul_mem (hWn a _).1 ih.1, add_mem_nonUnitsIn hloc (mul_mem_nonUnitsIn hloc (hWn a _).1 ih.2)
          (mul_mem_nonUnitsIn hloc ih.1 (hWn a _).2)⟩
    have hall : ∀ f ∈ R, δ f ∈ nonUnitsIn R := by
      intro f hf
      obtain ⟨cβ, hcR, hres⟩ := c.res.2.1 f hf
      set S := ∑ β, (∏ i, c.W i ^ (β i : ℕ)) * cβ β ^ ringExpChar L with hS
      have hsplit : f = (f - S) + S := by ring
      rw [hsplit, map_add]
      refine add_mem_nonUnitsIn hloc ?_ ?_
      · have hmem := hres
        rw [c.maxl] at hmem
        refine Submodule.span_induction (p := fun x _ => δ x ∈ nonUnitsIn R) ?_ ?_ ?_ ?_ hmem
        · rintro x (⟨a, ha, ha0, rfl⟩ | ⟨i, rfl⟩)
          · exact absurd (funext fun i : Fin c.r => absurd i.2 (by omega)) ha0
          · exact hrow (Sum.inr (Sum.inl i))
        · rw [map_zero]; exact zero_mem_nonUnitsIn R
        · intro x y _ _ hx hy; rw [map_add]; exact add_mem_nonUnitsIn hloc hx hy
        · intro r x hx ihx
          have hxN : x ∈ nonUnitsIn R := by rw [c.maxl]; exact hx
          rw [Subalgebra.smul_def, smul_eq_mul, hδmul]
          exact add_mem_nonUnitsIn hloc (mul_mem_nonUnitsIn hloc r.2 ihx)
            (by rw [mul_comm]; exact mul_mem_nonUnitsIn hloc (hδR _ r.2) hxN)
      · rw [hS, map_sum]
        refine Finset.sum_induction _ (fun x => x ∈ nonUnitsIn R) (fun a b ha hb => add_mem_nonUnitsIn hloc ha hb)
          (zero_mem_nonUnitsIn R) fun β _ => ?_
        rw [hδmul, hδp, mul_zero, zero_add]
        exact mul_mem_nonUnitsIn hloc (R.pow_mem (hcR β) _) (hprod β).2
    have htR' : t (ε l0) ∈ R := by
      induction (ε l0) using Fin.lastCases with
      | last => simp only [t, Fin.snoc_last]; exact hlU.1
      | cast a => simp only [t, Fin.snoc_castSucc]; exact hτR a
    have hval : δ (t (ε l0)) = (v' l0 : L) * lam := by
      rw [hδ]
      rw [Finset.sum_eq_single l0]
      · rw [hDt, if_pos rfl]
      · intro l _ hl; rw [hDt, if_neg (fun h => hl (ε.injective h)), mul_zero]
      · intro h; exact absurd (Finset.mem_univ l0) h
    have := (hall _ htR').2
    rw [hval] at this
    exact this (isUnitIn_mul hu0 hlU)
  refine ⟨c, fun l => col (ε l), ?_⟩
  convert key using 2
  ext i l
  rcases i with i | i | i
  · exact absurd i.2 (by omega)
  · simp only [Matrix.of_apply, Sum.elim_inr, Sum.elim_inl, u]; exact hent _ _
  · simp only [Matrix.of_apply, Sum.elim_inr, u]; exact hent _ _
end Desingularization.LogResolution.PBasisDegree.FirstOrderCoefficient

end

section
open PowerSeries
namespace Desingularization.LogResolution.PBasisDegree.FirstOrderCoefficient
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
variable {k L : Type u} [Field k] [Field L] [Algebra k L]

theorem alternating_sum_choose_mul_choose (e m p : ℕ) (hep : e < p) :
    (∑ k ∈ Finset.range p, (if m ≤ k then (-1 : ℤ) ^ (k - m) * (k.choose m) * (e.choose k) else 0)) =
      if e = m then 1 else 0 := by
  have h1 : ∑ k ∈ Finset.range p, (if m ≤ k then (-1 : ℤ) ^ (k - m) * (k.choose m) * (e.choose k) else 0) =
      ∑ k ∈ Finset.range (e + 1), (if m ≤ k then (-1 : ℤ) ^ (k - m) * (k.choose m) * (e.choose k) else 0) := by
    symm
    apply Finset.sum_subset
    · intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
    · intro k _ hk
      simp only [Finset.mem_range, not_lt] at hk
      rw [Nat.choose_eq_zero_of_lt (n := e) (k := k) (by omega)]; simp
  rw [h1]
  by_cases hme : m ≤ e
  · have h2 : ∑ k ∈ Finset.range (e + 1), (if m ≤ k then (-1 : ℤ) ^ (k - m) * (k.choose m) * (e.choose k) else 0) =
        ∑ j ∈ Finset.range (e - m + 1), (e.choose m : ℤ) * ((-1 : ℤ) ^ j * ((e - m).choose j)) := by
      rw [show e + 1 = m + (e - m + 1) by omega, Finset.sum_range_add]
      have h0 : ∑ k ∈ Finset.range m, (if m ≤ k then (-1 : ℤ) ^ (k - m) * (k.choose m) * (e.choose k) else 0) = 0 :=
        Finset.sum_eq_zero fun k hk => by simp only [Finset.mem_range] at hk; rw [if_neg (by omega)]
      rw [h0, zero_add]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [if_pos (by omega), show m + j - m = j by omega]
      have hc := Nat.choose_mul (n := e) (k := m + j) (s := m) (by omega)
      rw [show m + j - m = j by omega] at hc
      have hc' : ((e.choose (m + j) : ℤ) * ((m + j).choose m)) = (e.choose m) * ((e - m).choose j) := by
        exact_mod_cast hc
      rw [mul_assoc, mul_comm ((m + j).choose m : ℤ), hc']; ring
    rw [h2, ← Finset.mul_sum, Int.alternating_sum_range_choose]
    by_cases hem : e = m
    · subst hem; simp
    · rw [if_neg (by omega), if_neg hem, mul_zero]
  · rw [Finset.sum_eq_zero, if_neg (by omega)]
    intro k hk; simp only [Finset.mem_range] at hk; rw [if_neg (by omega)]

theorem coeff_C_add_C_mul_X_pow (a b : L) (e k : ℕ) :
    coeff k ((C a + C b * X : PowerSeries L) ^ e) = (e.choose k : L) * a ^ (e - k) * b ^ k := by
  rw [add_comm, add_pow, map_sum]
  have : ∀ m ∈ Finset.range (e + 1), coeff k ((C b * X) ^ m * (C a) ^ (e - m) * (e.choose m : PowerSeries L)) =
      if k = m then (e.choose m : L) * a ^ (e - m) * b ^ m else 0 := by
    intro m _
    have e1 : (C b * X) ^ m * (C a) ^ (e - m) * (e.choose m : PowerSeries L) =
        C ((e.choose m : L) * a ^ (e - m) * b ^ m) * X ^ m := by
      simp only [mul_pow, ← map_pow, map_mul, map_natCast]; ring
    rw [e1, coeff_C_mul_X_pow]
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · simp only [Finset.mem_range, not_lt] at h; rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

theorem prime_ringExpChar_of_one_lt (hp : 1 < ringExpChar L) : (ringExpChar L).Prime := by
  have := charP_ringExpChar_of_one_lt hp
  exact (CharP.char_is_prime_or_zero L (ringExpChar L)).resolve_right (by omega)

variable {n : ℕ}

theorem prod_ite_eq_C_prod_mul (i : Fin n) (P : PowerSeries L) (Q : Fin n → L) :
    (∏ j, if j = i then P else C (Q j)) = C (∏ j, if j = i then 1 else Q j) * P := by
  have e1 : ∀ j, (if j = i then P else C (Q j)) = (if j = i then P else 1) * C (if j = i then 1 else Q j) := by
    intro j; split_ifs <;> simp
  rw [Finset.prod_congr rfl fun j _ => e1 j, Finset.prod_mul_distrib, ← map_prod, mul_comm]
  congr 1
  rw [Finset.prod_ite_eq']; simp only [Finset.mem_univ, if_true]

theorem coeff_apply_prod_pow_mul_pow (hp : 1 < ringExpChar L) (ψ : L →+* PowerSeries L) (hψ0 : ∀ f, constantCoeff (ψ f) = f)
    (t : Fin n → L) (μ : L) (i : Fin n) (hψt : ∀ j, ψ (t j) = if j = i then C (t j) + C μ * X else C (t j))
    (e : Fin n → ℕ) (c : L) (k : ℕ) (hk : k < ringExpChar L) :
    coeff k (ψ ((∏ j, t j ^ e j) * c ^ ringExpChar L)) =
      (∏ j, if j = i then 1 else t j ^ e j) * (((e i).choose k : L) * t i ^ (e i - k) * μ ^ k) *
        c ^ ringExpChar L := by
  have := charP_ringExpChar_of_one_lt hp
  haveI : Fact (ringExpChar L).Prime := ⟨prime_ringExpChar_of_one_lt hp⟩
  haveI : CharP (PowerSeries L) (ringExpChar L) :=
    charP_of_injective_algebraMap (algebraMap L (PowerSeries L)).injective _
  have hprod : ψ (∏ j, t j ^ e j) = C (∏ j, if j = i then 1 else t j ^ e j) * (C (t i) + C μ * X) ^ e i := by
    rw [map_prod]
    have e1 : ∀ j, ψ (t j ^ e j) = if j = i then (C (t i) + C μ * X) ^ e i else C (t j ^ e j) := by
      intro j; rw [map_pow, hψt]; split_ifs with h
      · subst h; rfl
      · rw [map_pow]
    rw [Finset.prod_congr rfl fun j _ => e1 j, prod_ite_eq_C_prod_mul]
  obtain ⟨G, hG⟩ : ∃ G, ψ c = X * G + C c := ⟨_, by
    conv_lhs => rw [eq_X_mul_shift_add_const (ψ c), hψ0]⟩
  have hcp : ψ (c ^ ringExpChar L) = X ^ ringExpChar L * G ^ ringExpChar L + C (c ^ ringExpChar L) := by
    rw [map_pow, hG, add_pow_char, mul_pow, map_pow]
  rw [map_mul, hprod, hcp, mul_add]
  rw [map_add, show C (∏ j, if j = i then 1 else t j ^ e j) * (C (t i) + C μ * X) ^ e i *
      (X ^ ringExpChar L * G ^ ringExpChar L) =
      X ^ ringExpChar L * (C (∏ j, if j = i then 1 else t j ^ e j) * (C (t i) + C μ * X) ^ e i *
        G ^ ringExpChar L) by ring]
  rw [coeff_X_pow_mul', if_neg (by omega), zero_add, mul_comm, mul_assoc, coeff_C_mul, mul_comm, coeff_C_mul,
    coeff_C_add_C_mul_X_pow]
  ring

noncomputable def extraction (p : ℕ) (ψ : L →+* PowerSeries L) (ti μ : L) (m : ℕ) : L →+ L :=
  ∑ k ∈ Finset.range p, (if m ≤ k then (-1 : L) ^ (k - m) * (k.choose m : L) * ti ^ (k - m) * μ⁻¹ ^ k else 0) •
    ((coeff k).toAddMonoidHom.comp ψ.toAddMonoidHom)

theorem extraction_apply (p : ℕ) (ψ : L →+* PowerSeries L) (ti μ : L) (m : ℕ) (x : L) :
    extraction p ψ ti μ m x = ∑ k ∈ Finset.range p,
      (if m ≤ k then (-1 : L) ^ (k - m) * (k.choose m : L) * ti ^ (k - m) * μ⁻¹ ^ k else 0) * coeff k (ψ x) := by
  unfold extraction
  rw [AddMonoidHom.finsetSum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [AddMonoidHom.smul_apply, smul_eq_mul]
  rfl

theorem extraction_mem (R : Subalgebra k L) (p : ℕ) (ψ : L →+* PowerSeries L) (ti μ : L) (m : ℕ)
    (hψR : ∀ f ∈ R, ∀ k, coeff k (ψ f) ∈ R) (hti : ti ∈ R) (hμ : μ⁻¹ ∈ R) {x : L} (hx : x ∈ R) :
    extraction p ψ ti μ m x ∈ R := by
  rw [extraction_apply]
  refine Subalgebra.sum_mem _ fun k _ => R.mul_mem ?_ (hψR x hx k)
  split_ifs
  · exact R.mul_mem (R.mul_mem (R.mul_mem (R.pow_mem (R.neg_mem R.one_mem) _) (R.natCast_mem _))
      (R.pow_mem hti _)) (R.pow_mem hμ _)
  · exact R.zero_mem

theorem extraction_prod_pow_mul_pow (hp : 1 < ringExpChar L) (ψ : L →+* PowerSeries L) (hψ0 : ∀ f, constantCoeff (ψ f) = f)
    (t : Fin n → L) (μ : L) (hμ : μ ≠ 0) (i : Fin n)
    (hψt : ∀ j, ψ (t j) = if j = i then C (t j) + C μ * X else C (t j))
    (e : Fin n → ℕ) (he : e i < ringExpChar L) (m : ℕ) (c : L) :
    extraction (ringExpChar L) ψ (t i) μ m ((∏ j, t j ^ e j) * c ^ ringExpChar L) =
      if e i = m then (∏ j, t j ^ Function.update e i 0 j) * c ^ ringExpChar L else 0 := by
  rw [extraction_apply]
  set B := ∏ j, if j = i then 1 else t j ^ e j with hB
  have hterm : ∀ k ∈ Finset.range (ringExpChar L),
      (if m ≤ k then (-1 : L) ^ (k - m) * (k.choose m : L) * t i ^ (k - m) * μ⁻¹ ^ k else 0) *
        coeff k (ψ ((∏ j, t j ^ e j) * c ^ ringExpChar L)) =
      (((if m ≤ k then (-1 : ℤ) ^ (k - m) * (k.choose m) * ((e i).choose k) else 0 : ℤ)) : L) *
        (B * t i ^ (e i - m) * c ^ ringExpChar L) := by
    intro k hk
    rw [coeff_apply_prod_pow_mul_pow hp ψ hψ0 t μ i hψt e c k (Finset.mem_range.1 hk)]
    by_cases hmk : m ≤ k
    · rw [if_pos hmk, if_pos hmk]
      by_cases hke : k ≤ e i
      · have hpow : t i ^ (k - m) * t i ^ (e i - k) = t i ^ (e i - m) := by
          rw [← pow_add]; congr 1; omega
        have hμk : μ⁻¹ ^ k * μ ^ k = 1 := by rw [← mul_pow, inv_mul_cancel₀ hμ, one_pow]
        push_cast
        calc (-1 : L) ^ (k - m) * (k.choose m : L) * t i ^ (k - m) * μ⁻¹ ^ k *
              (B * ((e i).choose k * t i ^ (e i - k) * μ ^ k) * c ^ ringExpChar L)
            = (-1 : L) ^ (k - m) * (k.choose m : L) * ((e i).choose k : L) * B *
                (t i ^ (k - m) * t i ^ (e i - k)) * (μ⁻¹ ^ k * μ ^ k) * c ^ ringExpChar L := by ring
          _ = _ := by rw [hpow, hμk]; ring
      · rw [Nat.choose_eq_zero_of_lt (n := e i) (k := k) (by omega)]; simp
    · rw [if_neg hmk, if_neg hmk]; simp
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Int.cast_sum, alternating_sum_choose_mul_choose _ _ _ he]
  split_ifs with h
  · subst h
    rw [Nat.sub_self, pow_zero, mul_one, Int.cast_one, one_mul, hB]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : j = i
    · subst hj; simp
    · rw [if_neg hj, Function.update_of_ne hj]
  · simp

noncomputable def extractionComp (p : ℕ) (ψ : Fin n → L →+* PowerSeries L) (t : Fin n → L) (μ : L) (J : Fin n → ℕ) :
    List (Fin n) → L → L
  | [] => id
  | i :: l => fun x => extraction p (ψ i) (t i) μ (J i) (extractionComp p ψ t μ J l x)

theorem extractionComp_mem (R : Subalgebra k L) (p : ℕ) (ψ : Fin n → L →+* PowerSeries L) (t : Fin n → L) (μ : L)
    (J : Fin n → ℕ) (hψR : ∀ i, ∀ f ∈ R, ∀ k, coeff k (ψ i f) ∈ R) (htR : ∀ i, t i ∈ R) (hμ : μ⁻¹ ∈ R)
    (l : List (Fin n)) {x : L} (hx : x ∈ R) : extractionComp p ψ t μ J l x ∈ R := by
  induction l with
  | nil => exact hx
  | cons i l ih => exact extraction_mem R p (ψ i) (t i) μ (J i) (hψR i) (htR i) hμ ih

theorem extractionComp_sum_prod_pow_mul_pow (hp : 1 < ringExpChar L) (ψ : Fin n → L →+* PowerSeries L)
    (hψ0 : ∀ i f, constantCoeff (ψ i f) = f) (t : Fin n → L) (μ : L) (hμ : μ ≠ 0)
    (hψt : ∀ i j, ψ i (t j) = if j = i then C (t j) + C μ * X else C (t j))
    (J : Fin n → Fin (ringExpChar L)) (a : (Fin n → Fin (ringExpChar L)) → L) (l : List (Fin n)) (hl : l.Nodup) :
    extractionComp (ringExpChar L) ψ t μ (fun i => (J i : ℕ)) l (∑ I, (∏ j, t j ^ (I j : ℕ)) * a I ^ ringExpChar L) =
      ∑ I, if (∀ i ∈ l, I i = J i) then
        (∏ j, t j ^ (if j ∈ l then 0 else (I j : ℕ))) * a I ^ ringExpChar L else 0 := by
  induction l with
  | nil => simp [extractionComp]
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    show extraction _ (ψ i) (t i) μ (J i) (extractionComp _ ψ t μ _ l _) = _
    rw [ih hl.2, map_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    by_cases hc : ∀ x ∈ l, I x = J x
    · rw [if_pos hc]
      have hei : (if i ∈ l then 0 else (I i : ℕ)) = (I i : ℕ) := by rw [if_neg hl.1]
      rw [extraction_prod_pow_mul_pow hp (ψ i) (hψ0 i) t μ hμ i (hψt i) (fun j => if j ∈ l then 0 else (I j : ℕ))
        (by show (if i ∈ l then 0 else (I i : ℕ)) < _; rw [hei]; exact (I i).2) (J i) (a I)]
      simp only [hei]
      by_cases hij : (I i : ℕ) = J i
      · rw [if_pos hij, if_pos]
        · congr 1
          refine Finset.prod_congr rfl fun j _ => ?_
          congr 1
          by_cases hj : j = i
          · subst hj; simp
          · rw [Function.update_of_ne hj]; simp [hj]
        · intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · exact Fin.ext hij
          · exact hc x hx
      · rw [if_neg hij, if_neg]
        intro h; exact hij (congrArg Fin.val (h i List.mem_cons_self))
    · rw [if_neg hc, map_zero, if_neg]
      intro h; exact hc fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem mem_closure_pow_union_range_of_taylor (hp : 1 < ringExpChar L) (R : Subalgebra k L) (t : Fin n → L) (μ : L)
    (hb : ∀ f : L, ∃ a : (Fin n → Fin (ringExpChar L)) → L, f = ∑ I, (∏ i, t i ^ (I i : ℕ)) * a I ^ ringExpChar L)
    (htR : ∀ i, t i ∈ R) (hμ : IsUnitIn R μ) (ψ : Fin n → L →+* PowerSeries L)
    (hψ0 : ∀ i f, constantCoeff (ψ i f) = f)
    (hψt : ∀ i j, ψ i (t j) = if j = i then C (t j) + C μ * X else C (t j))
    (hψR : ∀ i, ∀ f ∈ R, ∀ k, coeff k (ψ i f) ∈ R)
    (hroot : ∀ x : L, x ^ ringExpChar L ∈ R → x ∈ R) :
    ∀ f ∈ R, f ∈ Subring.closure ({x | ∃ g ∈ R, x = g ^ ringExpChar L} ∪ Set.range t) := by
  intro f hf
  obtain ⟨a, ha⟩ := hb f
  have haR : ∀ J, a J ∈ R := by
    intro J
    apply hroot
    have hm := extractionComp_mem R (ringExpChar L) ψ t μ (fun i => (J i : ℕ)) hψR htR hμ.2.2 (List.finRange n) hf
    rw [ha, extractionComp_sum_prod_pow_mul_pow hp ψ hψ0 t μ hμ.2.1 hψt J a _ (List.nodup_finRange n)] at hm
    have e : (∑ I, if (∀ i ∈ List.finRange n, I i = J i) then
        (∏ j, t j ^ (if j ∈ List.finRange n then 0 else (I j : ℕ))) * a I ^ ringExpChar L else 0) =
        a J ^ ringExpChar L := by
      rw [Finset.sum_eq_single J]
      · simp
      · intro I _ hI; rw [if_neg]; intro h; exact hI (funext fun i => h i (List.mem_finRange i))
      · intro h; exact absurd (Finset.mem_univ J) h
    rwa [e] at hm
  have ht' : ∀ i, t i ∈ Subring.closure ({x | ∃ g ∈ R, x = g ^ ringExpChar L} ∪ Set.range t) :=
    fun i => Subring.subset_closure (Or.inr ⟨i, rfl⟩)
  have ha' : ∀ I, a I ^ ringExpChar L ∈ Subring.closure ({x | ∃ g ∈ R, x = g ^ ringExpChar L} ∪ Set.range t) :=
    fun I => Subring.subset_closure (Or.inl ⟨a I, haR I, rfl⟩)
  rw [ha]
  exact sum_mem fun I _ => mul_mem (prod_mem fun i _ => pow_mem (ht' i) _) (ha' I)
end Desingularization.LogResolution.PBasisDegree.FirstOrderCoefficient

end

section
open MvPowerSeries
namespace Desingularization.LogResolution.PBasisDegree.FirstOrderCoefficient
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
variable {k L : Type u} [Field k] [Field L] [Algebra k L]

noncomputable def restrictToVar {σ : Type} [DecidableEq σ] (i : σ) : MvPowerSeries σ L →+* PowerSeries L where
  toFun F := PowerSeries.mk fun n => coeff (Finsupp.single i n) F
  map_one' := by
    ext n; rw [PowerSeries.coeff_mk, coeff_one, PowerSeries.coeff_one]
    by_cases h : n = 0
    · subst h; simp
    · rw [if_neg (by simpa using h), if_neg h]
  map_mul' F G := by
    ext n
    rw [PowerSeries.coeff_mk, coeff_mul, PowerSeries.coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [PowerSeries.coeff_mk]; rfl
  map_zero' := by ext n; simp
  map_add' F G := by ext n; simp

theorem coeff_restrictToVar {σ : Type} [DecidableEq σ] (i : σ) (F : MvPowerSeries σ L) (n : ℕ) :
    PowerSeries.coeff n (restrictToVar i F) = coeff (Finsupp.single i n) F := by
  show PowerSeries.coeff n (PowerSeries.mk fun n => coeff (Finsupp.single i n) F) = _
  exact PowerSeries.coeff_mk _ _

theorem restrictToVar_C {σ : Type} [DecidableEq σ] (i : σ) (a : L) : restrictToVar i (C a : MvPowerSeries σ L) = PowerSeries.C a := by
  ext n; rw [coeff_restrictToVar, coeff_C, PowerSeries.coeff_C]
  by_cases h : n = 0
  · subst h; simp
  · rw [if_neg (by simpa using h), if_neg h]

theorem restrictToVar_X {σ : Type} [DecidableEq σ] (i j : σ) :
    restrictToVar i (X j : MvPowerSeries σ L) = if j = i then PowerSeries.X else 0 := by
  ext n; rw [coeff_restrictToVar, coeff_X]
  by_cases hj : j = i
  · subst hj; rw [if_pos rfl, PowerSeries.coeff_X]
    by_cases hn : n = 1
    · subst hn; simp
    · rw [if_neg, if_neg hn]; intro h; exact hn (Finsupp.single_injective _ h)
  · rw [if_neg hj, if_neg, map_zero]
    intro h
    rcases Finsupp.single_eq_single_iff _ _ _ _ |>.1 h with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact hj h1.symm
    · exact one_ne_zero h2

theorem restrictToVar_expansion_mul_pow_of_mem_component {j : ℕ} (G : TorusGrading k L j) (tor : LocalPresentation k L) (htor : IsTorusPresentation G tor) (s0 : Fin tor.N) (s0' : Fin j)
    (hs : (s0 : ℕ) = s0') (w : Fin j → ℤ) (f : L) (hf : f ∈ G.pc w) :
    restrictToVar s0 (tor.τ f) * (1 + PowerSeries.X) ^ (-w s0').toNat =
      PowerSeries.C f * (1 + PowerSeries.X) ^ (w s0').toNat := by
  classical
  obtain ⟨-, -, h, hτ⟩ := htor
  have e := congrArg (restrictToVar s0) (hτ w f hf)
  have hp : ∀ n : Fin tor.N → ℕ, restrictToVar s0 (∏ i : Fin tor.N, (1 + X i) ^ n i : MvPowerSeries (Fin tor.N) L) =
      (1 + PowerSeries.X) ^ n s0 := by
    intro n
    rw [map_prod]
    have : ∀ i, restrictToVar s0 ((1 + X i) ^ n i : MvPowerSeries (Fin tor.N) L) =
        if s0 = i then (1 + PowerSeries.X) ^ n i else 1 := by
      intro i
      rw [map_pow, map_add, map_one, restrictToVar_X]
      by_cases hi : i = s0
      · subst hi; simp
      · rw [if_neg hi, if_neg (Ne.symm hi), add_zero, one_pow]
    rw [Finset.prod_congr rfl fun i _ => this i, Finset.prod_ite_eq]; simp
  rw [map_mul, map_mul, restrictToVar_C, hp, hp] at e
  have hc : Fin.cast h s0 = s0' := Fin.ext (by simpa using hs)
  rw [hc] at e
  exact e

theorem restrictToVar_expansion_of_weight_eq_zero {j : ℕ} (G : TorusGrading k L j) (tor : LocalPresentation k L) (htor : IsTorusPresentation G tor) (s0 : Fin tor.N) (s0' : Fin j)
    (hs : (s0 : ℕ) = s0') (w : Fin j → ℤ) (f : L) (hf : f ∈ G.pc w) (hw : w s0' = 0) :
    restrictToVar s0 (tor.τ f) = PowerSeries.C f := by
  have e := restrictToVar_expansion_mul_pow_of_mem_component G tor htor s0 s0' hs w f hf
  rw [hw] at e; simpa using e

theorem restrictToVar_expansion_of_weight_eq_one {j : ℕ} (G : TorusGrading k L j) (tor : LocalPresentation k L) (htor : IsTorusPresentation G tor) (s0 : Fin tor.N) (s0' : Fin j)
    (hs : (s0 : ℕ) = s0') (w : Fin j → ℤ) (f : L) (hf : f ∈ G.pc w) (hw : w s0' = 1) :
    restrictToVar s0 (tor.τ f) = PowerSeries.C f + PowerSeries.C f * PowerSeries.X := by
  have e := restrictToVar_expansion_mul_pow_of_mem_component G tor htor s0 s0' hs w f hf
  rw [hw] at e; simp at e; rw [e]; ring

theorem mem_of_pow_ringExpChar_mem_of_integrallyClosed (R : Subalgebra k L) (h : ∀ x : L, IsIntegral R x → x ∈ R) (hp : 1 < ringExpChar L) :
    ∀ x : L, x ^ ringExpChar L ∈ R → x ∈ R := by
  intro x hx
  apply h
  refine ⟨Polynomial.X ^ ringExpChar L - Polynomial.C ⟨_, hx⟩, Polynomial.monic_X_pow_sub_C _ (by omega), ?_⟩
  simp [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow]

section
variable (π : IdealSheaf k L) (R : Subalgebra k L) (N tor : LocalPresentation k L) (τ : Fin N.N → L) (lam : L) {j : ℕ}
  (G : TorusGrading k L j) (s0 : Fin tor.N) (s0' : Fin j)

noncomputable def univariateTaylor : Fin (N.N + 1) → L →+* PowerSeries L := fun m =>
  Fin.lastCases (motive := fun _ => L →+* PowerSeries L) ((restrictToVar s0).comp tor.τ.toRingHom)
    (fun a => (restrictToVar a).comp N.τ.toRingHom) m

theorem univariateTaylor_snoc (htor : IsTorusPresentation G tor) (hs : (s0 : ℕ) = s0')
    (hτN : ∀ a, N.τ (τ a) = C (τ a) + C lam * X a) (hlN : N.τ lam = C lam)
    (hwτ : ∀ a, ∃ w, τ a ∈ G.pc w ∧ w s0' = 0) (hwl : ∃ w, lam ∈ G.pc w ∧ w s0' = 1) (m m' : Fin (N.N + 1)) :
    univariateTaylor N tor s0 m ((Fin.snoc τ lam : Fin (N.N + 1) → L) m') =
      if m' = m then PowerSeries.C ((Fin.snoc τ lam : Fin (N.N + 1) → L) m') +
        PowerSeries.C lam * PowerSeries.X
      else PowerSeries.C ((Fin.snoc τ lam : Fin (N.N + 1) → L) m') := by
  induction m using Fin.lastCases with
  | last =>
    induction m' using Fin.lastCases with
    | last =>
      obtain ⟨w, hw, hw1⟩ := hwl
      simp only [univariateTaylor, Fin.lastCases_last, Fin.snoc_last, if_pos, RingHom.comp_apply]
      exact restrictToVar_expansion_of_weight_eq_one G tor htor s0 s0' hs w lam hw hw1
    | cast a =>
      obtain ⟨w, hw, hw0⟩ := hwτ a
      simp only [univariateTaylor, Fin.lastCases_last, Fin.snoc_castSucc, RingHom.comp_apply]
      rw [if_neg (Fin.castSucc_ne_last a)]
      exact restrictToVar_expansion_of_weight_eq_zero G tor htor s0 s0' hs w _ hw hw0
  | cast b =>
    induction m' using Fin.lastCases with
    | last =>
      simp only [univariateTaylor, Fin.lastCases_castSucc, Fin.snoc_last, RingHom.comp_apply]
      rw [if_neg (Fin.castSucc_ne_last b).symm]
      show restrictToVar b (N.τ lam) = _
      rw [hlN, restrictToVar_C]
    | cast a =>
      simp only [univariateTaylor, Fin.lastCases_castSucc, Fin.snoc_castSucc, RingHom.comp_apply, Fin.castSucc_inj]
      show restrictToVar b (N.τ (τ a)) = _
      rw [hτN, map_add, map_mul, restrictToVar_C, restrictToVar_C, restrictToVar_X]
      by_cases h : a = b
      · rw [if_pos h, if_pos h]
      · rw [if_neg h, if_neg h, mul_zero, add_zero]

theorem mem_closure_pow_union_range_of_isTorusPresentation (hloc : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsLocalSubalgebra R) (hp : 1 < ringExpChar L)
    (hb : ∀ f : L, ∃! a : (Fin (N.N + 1) → Fin (ringExpChar L)) → L,
      f = ∑ I, (∏ i, (Fin.snoc τ lam : Fin (N.N + 1) → L) i ^ (I i : ℕ)) * a I ^ ringExpChar L)
    (hτR : ∀ a, τ a ∈ R) (hlU : IsUnitIn R lam)
    (hτN : ∀ a, N.τ (τ a) = C (τ a) + C lam * X a) (hlN : N.τ lam = C lam)
    (hNR : ∀ f ∈ R, HasCoeffsIn R (N.τ f)) (htR : ∀ f ∈ R, HasCoeffsIn R (tor.τ f))
    (htor : IsTorusPresentation G tor) (hs : (s0 : ℕ) = s0')
    (hwτ : ∀ a, ∃ w, τ a ∈ G.pc w ∧ w s0' = 0) (hwl : ∃ w, lam ∈ G.pc w ∧ w s0' = 1)
    (hroot : ∀ x : L, x ^ ringExpChar L ∈ R → x ∈ R) :
    ∀ f ∈ R, f ∈ Subring.closure ({x | ∃ g ∈ R, x = g ^ ringExpChar L} ∪
      Set.range (Fin.snoc τ lam : Fin (N.N + 1) → L)) := by
  refine mem_closure_pow_union_range_of_taylor hp R (Fin.snoc τ lam) lam (fun f => (hb f).exists) ?_ hlU (univariateTaylor N tor s0) ?_
    (univariateTaylor_snoc N tor τ lam G s0 s0' htor hs hτN hlN hwτ hwl) ?_ hroot
  · intro m
    induction m using Fin.lastCases with
    | last => simp only [Fin.snoc_last]; exact hlU.1
    | cast a => simp only [Fin.snoc_castSucc]; exact hτR a
  · intro m f
    induction m using Fin.lastCases with
    | last =>
      simp only [univariateTaylor, Fin.lastCases_last, RingHom.comp_apply]
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_restrictToVar, Finsupp.single_zero,
        coeff_zero_eq_constantCoeff_apply]; exact tor.id0 f
    | cast a =>
      simp only [univariateTaylor, Fin.lastCases_castSucc, RingHom.comp_apply]
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_restrictToVar, Finsupp.single_zero,
        coeff_zero_eq_constantCoeff_apply]; exact N.id0 f
  · intro m f hf n
    induction m using Fin.lastCases with
    | last =>
      simp only [univariateTaylor, Fin.lastCases_last, RingHom.comp_apply]
      rw [coeff_restrictToVar]; exact htR f hf _
    | cast a =>
      simp only [univariateTaylor, Fin.lastCases_castSucc, RingHom.comp_apply]
      rw [coeff_restrictToVar]; exact hNR f hf _

theorem isRationalModulo_coe_mvPolynomial (R : Subalgebra k L) {σ : Type} (P : MvPolynomial σ L) (hP : ∀ d, P.coeff d ∈ R) :
    IsRationalModulo (R : Set L) 0 (P : MvPowerSeries σ L) := by
  classical
  exact ⟨1, P, 0, fun d => by rw [MvPolynomial.coeff_one]; split_ifs; exact R.one_mem; exact R.zero_mem, hP,
    by simp, fun d => by simp, by simp⟩

theorem isRationalAt_expansion_of_one_mem (hloc : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsLocalSubalgebra R) (hp : 1 < ringExpChar L)
    (hb : ∀ f : L, ∃! a : (Fin (N.N + 1) → Fin (ringExpChar L)) → L,
      f = ∑ I, (∏ i, (Fin.snoc τ lam : Fin (N.N + 1) → L) i ^ (I i : ℕ)) * a I ^ ringExpChar L)
    (hτR : ∀ a, τ a ∈ R) (hlU : IsUnitIn R lam)
    (hτN : ∀ a, N.τ (τ a) = C (τ a) + C lam * X a) (hlN : N.τ lam = C lam)
    (hNR : ∀ f ∈ R, HasCoeffsIn R (N.τ f)) (htR : ∀ f ∈ R, HasCoeffsIn R (tor.τ f))
    (htor : IsTorusPresentation G tor) (hs : (s0 : ℕ) = s0')
    (hwτ : ∀ a, ∃ w, τ a ∈ G.pc w ∧ w s0' = 0) (hwl : ∃ w, lam ∈ G.pc w ∧ w s0' = 1)
    (hroot : ∀ x : L, x ^ ringExpChar L ∈ R → x ∈ R) (h1 : (1 : L) ∈ π R) :
    IsRationalAt π R N.τ := by
  classical
  refine ⟨⟨hp, fun f hf => hf.1, fun f hf => ?_⟩, fun m hm => ⟨1, ?_, ?_⟩⟩
  · refine Subring.closure_mono ?_ (mem_closure_pow_union_range_of_isTorusPresentation R N tor τ lam G s0 s0' hloc hp hb hτR hlU hτN hlN hNR htR htor hs
      hwτ hwl hroot f hf)
    rintro x (hx | ⟨m, rfl⟩)
    · exact Or.inl hx
    · right
      induction m using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last]
        refine ⟨hlU.1, ?_⟩
        rw [hlN, ← MvPolynomial.coe_C]
        exact isRationalModulo_coe_mvPolynomial R _ fun d => by rw [MvPolynomial.coeff_C]; split_ifs; exact hlU.1; exact R.zero_mem
      | cast a =>
        simp only [Fin.snoc_castSucc]
        refine ⟨hτR a, ?_⟩
        rw [hτN a, show (C (τ a) + C lam * X a : MvPowerSeries (Fin N.N) L) =
          ((MvPolynomial.C (τ a) + MvPolynomial.C lam * MvPolynomial.X a : MvPolynomial (Fin N.N) L) :
            MvPowerSeries (Fin N.N) L) by simp]
        refine isRationalModulo_coe_mvPolynomial R _ fun d => ?_
        rw [MvPolynomial.coeff_add_apply, MvPolynomial.coeff_C, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X']
        refine R.add_mem ?_ (R.mul_mem hlU.1 ?_)
        · split_ifs; exact hτR a; exact R.zero_mem
        · split_ifs; exact R.one_mem; exact R.zero_mem
  · obtain ⟨hmR, hm0, hmrad⟩ := hm
    obtain ⟨-, n, hn⟩ := hmrad h1
    rw [one_pow] at hn
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hn
    rw [div_one]
    refine ⟨hmR, hm0, ?_⟩
    have : (r : L) * m = 1 := hr
    rw [inv_eq_of_mul_eq_one_left this]; exact r.2
  · rw [inv_one, map_one, one_mul, map_one]
    exact ⟨1, 1, 0, fun d => by rw [MvPolynomial.coeff_one]; split_ifs; exact R.one_mem; exact R.zero_mem,
      fun d => by rw [MvPolynomial.coeff_one]; split_ifs; exact R.one_mem; exact R.zero_mem, by simp,
      fun d => by simp, by simp⟩

theorem isLogSubmersive_wordExpansion_of_isTorusPresentation (hloc : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsLocalSubalgebra R)
    (hb : ∀ f : L, ∃! a : (Fin (N.N + 1) → Fin (ringExpChar L)) → L,
      f = ∑ I, (∏ i, (Fin.snoc τ lam : Fin (N.N + 1) → L) i ^ (I i : ℕ)) * a I ^ ringExpChar L)
    (hτR : ∀ a, τ a ∈ R) (hlU : IsUnitIn R lam)
    (hτN : ∀ a, N.τ (τ a) = C (τ a) + C lam * X a) (hlN : N.τ lam = C lam)
    (hNR : ∀ f ∈ R, HasCoeffsIn R (N.τ f)) (htR : ∀ f ∈ R, HasCoeffsIn R (tor.τ f))
    (htor : IsTorusPresentation G tor) (hs : (s0 : ℕ) = s0')
    (hwτ : ∀ a, ∃ w, τ a ∈ G.pc w ∧ w s0' = 0) (hwl : ∃ w, lam ∈ G.pc w ∧ w s0' = 1)
    (h1 : (1 : L) ∈ π R) (hgood : IsLogRegular π R) :
    IsLogSubmersive π R (wordExpansion [tor, N]) := by
  refine isLogSubmersive_wordExpansion_of_firstOrderCoeff π R hloc N tor τ lam hb hτR hlU hτN hlN hNR htR s0 (fun a => ?_) ?_ h1 hgood
  · obtain ⟨w, hw, hw0⟩ := hwτ a
    have e := congrArg (PowerSeries.coeff 1) (restrictToVar_expansion_of_weight_eq_zero G tor htor s0 s0' hs w _ hw hw0)
    rw [coeff_restrictToVar, PowerSeries.coeff_C] at e; simpa using e
  · obtain ⟨w, hw, hw1⟩ := hwl
    have e := congrArg (PowerSeries.coeff 1) (restrictToVar_expansion_of_weight_eq_one G tor htor s0 s0' hs w _ hw hw1)
    rw [coeff_restrictToVar] at e; simpa using e
end
end Desingularization.LogResolution.PBasisDegree.FirstOrderCoefficient

end

section
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.NullChartFamily
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes

section
variable {k : Type u} [Field k]

theorem coeff_eq_lam_mul_of_ne_zero_of_mem_adjoin (hp : (ringExpChar k).Prime) (hNK : PBasisAndCoeffBoundOfMinorNeZero k) {K L : Type u} [Field K] [Algebra k K] [Field L]
    (i : K →+* L) {e q l D : ℕ} (s : Fin e → k) (δ : Fin e → Derivation ℤ k k) (θ : Fin q → K)
    (g : Fin l → MvPolynomial (Fin q) k) (σv : Fin l ⊕ Fin D ≃ Fin q ⊕ Fin e) (hG : IsPBasisWithDualDerivations K s δ D)
    (hlD : l + D = q + e) (hg : ∀ a, MvPolynomial.aeval θ (g a) = 0)
    (hch : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart (Algebra.adjoin k (Set.range θ)))
    (hj : ((jacobianAt δ θ g).submatrix id (fun a => σv (Sum.inl a))).det ≠ 0) (lam : L) (O : Subring L)
    (hAO : ∀ a ∈ Algebra.adjoin k (Set.range θ), i a ∈ O) (hlO : lam ∈ O)
    (hljO : lam / i ((jacobianAt δ θ g).submatrix id (fun a => σv (Sum.inl a))).det ∈ O)
    (hQO : ∀ C' : Fin l → Fin q ⊕ Fin e, Function.Injective C' →
      i ((jacobianAt δ θ g).submatrix id C').det / i ((jacobianAt δ θ g).submatrix id (fun a => σv (Sum.inl a))).det ∈ O)
    (N : ℕ) (τ : L →+* MvPowerSeries (Fin N) L) (hN : N = D) (h0 : ∀ f, constantCoeff (τ f) = f)
    (hτ : ∀ a : Fin D, τ (i (Sum.elim θ (fun m => algebraMap k K (s m)) (σv (Sum.inr a)))) =
      C (i (Sum.elim θ (fun m => algebraMap k K (s m)) (σv (Sum.inr a)))) + C lam * X (Fin.cast hN.symm a))
    (hl : τ lam = C lam) :
    ∀ f ∈ Algebra.adjoin k (Set.range θ), ∀ d : Fin N →₀ ℕ, d ≠ 0 → ∃ o ∈ O, coeff d (τ (i f)) = lam * o := by
  subst hN
  let _ : Algebra K L := i.toAlgebra
  intro f hf d hd
  have hτ' : ∀ a : Fin N, τ (algebraMap K L (Sum.elim θ (fun m => algebraMap k K (s m)) (σv (Sum.inr a)))) =
      C (algebraMap K L (Sum.elim θ (fun m => algebraMap k K (s m)) (σv (Sum.inr a)))) + C lam * X a := by
    intro a; have := hτ a; simp only [Fin.cast_eq_self] at this; exact this
  obtain ⟨o, ho, he⟩ := (hNK hp K L e q l N s δ θ g σv lam O τ hG hlD hg hch hj hAO hlO hljO hQO h0 hτ' hl).2 f hf d hd
  refine ⟨(lam / i ((jacobianAt δ θ g).submatrix id (fun a => σv (Sum.inl a))).det) ^ (d.degree - 1) * o,
    O.mul_mem (O.pow_mem hljO _) ho, ?_⟩
  rw [show coeff d (τ (i f)) = coeff d (τ (algebraMap K L f)) from rfl, he]
  simp only [show ∀ x, algebraMap K L x = i x from fun _ => rfl]; ring

end

section
variable {k : Type u} [Field k]

theorem mem_normalization_of_mem {L : Type u} [Field L] [Algebra k L] {S : Subalgebra k L} {x : L} (hx : x ∈ S) :
    x ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalization S :=
  (NullChart.PowerSeriesRescaling.mem_normalization_iff S x).2 (isIntegral_algebraMap (x := (⟨x, hx⟩ : S)))

theorem generators_mem_normalization_nullChartSubalgebra {e q : ℕ} (δ : Fin e → Derivation ℤ k k) (D M N₁ : ℕ) {K L : Type u} [Field K] [Algebra k K]
    [Field L] [Algebra k L] (i : K →ₐ[k] L) (θ : Fin q → K) (j ϖ : K) (lam : L) :
    (∀ a ∈ Algebra.adjoin k (Set.range θ), i a ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalization (nullChartSubalgebra k δ D M N₁ i θ j ϖ lam)) ∧
    (∀ x ∈ jacobianMinors δ θ D, i x / i j ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalization (nullChartSubalgebra k δ D M N₁ i θ j ϖ lam)) ∧
    lam ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalization (nullChartSubalgebra k δ D M N₁ i θ j ϖ lam) ∧
    lam / (i j ^ 2 * i ϖ ^ M) ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalization (nullChartSubalgebra k δ D M N₁ i θ j ϖ lam) ∧
    i ϖ ^ N₁ / lam ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalization (nullChartSubalgebra k δ D M N₁ i θ j ϖ lam) := by
  refine ⟨fun a ha => mem_normalization_of_mem (Algebra.subset_adjoin (Or.inl (Or.inl ⟨a, ha, rfl⟩))),
    fun x hx => mem_normalization_of_mem (Algebra.subset_adjoin (Or.inl (Or.inr ⟨x, hx, rfl⟩))),
    mem_normalization_of_mem (Algebra.subset_adjoin (Or.inr (Set.mem_insert _ _))),
    mem_normalization_of_mem (Algebra.subset_adjoin (Or.inr (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))),
    mem_normalization_of_mem (Algebra.subset_adjoin (Or.inr (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))))⟩

theorem ringExpChar_eq_and_charP_of_prime {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L] (hp : (ringExpChar k).Prime) :
    ringExpChar K = ringExpChar k ∧ ringExpChar L = ringExpChar k ∧ CharP K (ringExpChar k) ∧ CharP L (ringExpChar k) := by
  have hck : CharP k (ringExpChar k) := by
    have e2 : ringExpChar k = ringChar k := by
      have h1 : ringExpChar k = max (ringChar k) 1 := rfl
      have := hp.two_le; omega
    rw [e2]; exact ringChar.charP k
  have hK : CharP K (ringExpChar k) := (Algebra.charP_iff k K _).1 hck
  have hL : CharP L (ringExpChar k) := (Algebra.charP_iff k L _).1 hck
  have e1 : ∀ (F : Type u) [Field F], CharP F (ringExpChar k) → ringExpChar F = ringExpChar k := by
    intro F _ hF
    have e1 : ringChar F = ringExpChar k := ringChar.eq F _
    have h1 : ringExpChar F = max (ringChar F) 1 := rfl
    have := hp.two_le; omega
  exact ⟨e1 K hK, e1 L hL, hK, hL⟩

theorem exists_isNullPresentation_on_chart (hp : (ringExpChar k).Prime) (hNF : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizationFinite k)
    {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L] (i : K →ₐ[k] L)
    {e q l D : ℕ} (M N₁ : ℕ) (s : Fin e → k) (δ : Fin e → Derivation ℤ k k) (θ : Fin q → K)
    (g : Fin l → MvPolynomial (Fin q) k) (σv : Fin l ⊕ Fin D ≃ Fin q ⊕ Fin e) (ϖ : K) (lam : L)
    (hG : IsPBasisWithDualDerivations K s δ D) (hlD : l + D = q + e) (hg : ∀ a, MvPolynomial.aeval θ (g a) = 0)
    (hch : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart (Algebra.adjoin k (Set.range θ)))
    (hj : ((jacobianAt δ θ g).submatrix id (fun a => σv (Sum.inl a))).det ≠ 0)
    (hϖA : ϖ ∈ Algebra.adjoin k (Set.range θ)) (hϖ0 : ϖ ≠ 0) (hM : 2 ≤ M)
    (htr : Transcendental i.fieldRange lam) (htop : IntermediateField.adjoin k (Set.range i ∪ {lam}) = ⊤) :
    ∃ P : LocalPresentation k L, P.N = D ∧ P.T = lam ∧ P.τ lam = C lam ∧
      P.IsAdaptedToChart (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalization (nullChartSubalgebra k δ D M N₁ i θ
        ((jacobianAt δ θ g).submatrix id (fun a => σv (Sum.inl a))).det ϖ lam)) ∧ P.IsGroupLaw ∧
      IsNullPresentation (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalization (nullChartSubalgebra k δ D M N₁ i θ
        ((jacobianAt δ θ g).submatrix id (fun a => σv (Sum.inl a))).det ϖ lam)) P lam ∧
      HasPolynomialApproximation P (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalization (nullChartSubalgebra k δ D M N₁ i θ
        ((jacobianAt δ θ g).submatrix id (fun a => σv (Sum.inl a))).det ϖ lam)) ∧
      Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalization (nullChartSubalgebra k δ D M N₁ i θ
        ((jacobianAt δ θ g).submatrix id (fun a => σv (Sum.inl a))).det ϖ lam)) ∧
      (∀ f ∈ Algebra.adjoin k (Set.range θ), ∀ d : Fin P.N →₀ ℕ, d ≠ 0 → ∃ o ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalization
        (nullChartSubalgebra k δ D M N₁ i θ ((jacobianAt δ θ g).submatrix id (fun a => σv (Sum.inl a))).det ϖ lam),
        coeff d (P.τ (i f)) = lam * o) ∧
      ∃ τ : Fin P.N → L, (∀ a, ∃ b ∈ Algebra.adjoin k (Set.range θ),
          (b ∈ Set.range θ ∨ b ∈ Set.range (algebraMap k K)) ∧ τ a = i b) ∧
        Desingularization.LogResolution.ThickLocalUniformization.IsPBasis (ringExpChar L) (Fin.snoc τ lam : Fin (P.N + 1) → L) ∧
        ∀ a, P.τ (τ a) = C (τ a) + C lam * X a := by
  obtain rfl : l = q + e - D := by omega
  obtain ⟨hKk, hLk, hcK, hcL⟩ := ringExpChar_eq_and_charP_of_prime (K := K) (L := L) hp
  let _ : Algebra K L := i.toRingHom.toAlgebra
  haveI : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq fun c => (i.commutes c).symm
  have hiE : IsScalarTower.toAlgHom k K L = i := AlgHom.ext fun _ => rfl
  have htr' := Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.TorificChartData.ResidueFieldPBasis.transcendental_of_transcendental_fieldRange i lam htr
  have htop' := Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.TorificChartData.ResidueFieldPBasis.adjoin_singleton_eq_top i lam htop
  obtain ⟨P, hT, hε, ⟨hN, hτ⟩, hGrp, hAlg⟩ := NullPresentationChart.nullPresentationChart k hp K L e q (q + e - D) D M N₁ s δ θ g σv
    ϖ lam hG hlD hg hj hϖA hϖ0 hM htr' htop' hch
  rw [hiE] at hAlg
  set j := ((jacobianAt δ θ g).submatrix id (fun a => σv (Sum.inl a))).det with hjdef
  set O := Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalization (nullChartSubalgebra k δ D M N₁ i θ j ϖ lam) with hO
  obtain ⟨hAO, hJO, hlO, hrO, -⟩ := generators_mem_normalization_nullChartSubalgebra δ D M N₁ i θ j ϖ lam
  have hjA : j ∈ Algebra.adjoin k (Set.range θ) := NullChart.JacobianAndPBasis.det_submatrix_jacobianAt_mem_adjoin_range δ θ g _
  have hϖ' : i ϖ ≠ 0 := (map_ne_zero _).2 hϖ0
  have hj' : i j ≠ 0 := (map_ne_zero _).2 hj
  have hljO : lam / i j ∈ O := by
    have e : lam / i j = lam / (i j ^ 2 * i ϖ ^ M) * i j * i ϖ ^ M := by field_simp
    rw [e]; exact O.mul_mem (O.mul_mem hrO (hAO _ hjA)) (O.pow_mem (hAO _ hϖA) _)
  have hQO : ∀ C' : Fin (q + e - D) → Fin q ⊕ Fin e, Function.Injective C' →
      i ((jacobianAt δ θ g).submatrix id C').det / i j ∈ O :=
    fun C' hC' => hJO _ ⟨g, C', hg, hC', rfl⟩
  have hO3 : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart O := by
    refine (hNF (nullChartSubalgebra_fg k δ D M N₁ i θ j ϖ lam) ?_).1
    have hAO3 : ∀ a ∈ Algebra.adjoin k (Set.range θ), algebraMap K L a ∈ nullChartSubalgebra k δ D M N₁ i θ j ϖ lam :=
      fun a ha => Algebra.subset_adjoin (Or.inl (Or.inl ⟨a, ha, rfl⟩))
    exact NullChart.JacobianAndPBasis.exists_mem_eq_div_of_adjoin_eq_top _ hch.2.1 lam htop' _ hAO3 (Algebra.subset_adjoin (Or.inr (Set.mem_insert _ _)))
  rcases P with ⟨N, τ, id0, T, ε, fixT⟩
  simp only at hT hε hN hτ hGrp hAlg ⊢
  subst hN hT
  haveI : Fact (ringExpChar K).Prime := ⟨hKk ▸ hp⟩
  haveI : CharP K (ringExpChar K) := hKk ▸ hcK
  haveI : CharP L (ringExpChar K) := hKk ▸ hcL
  let τB : Fin N → K := fun a => Sum.elim θ (fun m => algebraMap k K (s m)) (σv (Sum.inr a))
  have hτB : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis (ringExpChar K) τB :=
    (Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.pBasisAndCoeffBoundOfMinorNeZero k hp K K e q (q + e - N) N s δ θ g σv 0 ⊤ (C : K →+* MvPowerSeries (Fin N) K) hG hlD hg hch hj
      (fun _ _ => Subring.mem_top _) (Subring.mem_top _) (Subring.mem_top _) (fun _ _ => Subring.mem_top _)
      (fun f => by simp) (fun a => by simp) (by simp)).1
  have hsn := NullChart.JacobianAndPBasis.isPBasis_snoc_of_transcendental_of_adjoin_eq_top (ringExpChar K) τB hτB T htr' htop'
  have hτA : ∀ a, τB a ∈ Algebra.adjoin k (Set.range θ) := by
    intro a
    show Sum.elim θ (fun m => algebraMap k K (s m)) (σv (Sum.inr a)) ∈ _
    rcases σv (Sum.inr a) with b | m
    · exact Algebra.subset_adjoin ⟨b, rfl⟩
    · exact Subalgebra.algebraMap_mem _ _
  have hτR : ∀ a, τB a ∈ Set.range θ ∨ τB a ∈ Set.range (algebraMap k K) := by
    intro a
    show Sum.elim θ (fun m => algebraMap k K (s m)) (σv (Sum.inr a)) ∈ Set.range θ ∨
      Sum.elim θ (fun m => algebraMap k K (s m)) (σv (Sum.inr a)) ∈ Set.range (algebraMap k K)
    rcases σv (Sum.inr a) with b | m
    · exact Or.inl ⟨b, rfl⟩
    · exact Or.inr ⟨s m, rfl⟩
  have hτ' : ∀ a, τ (i (τB a)) = C (i (τB a)) + C T * X a := by
    intro a; have := hτ a; simp only [Fin.cast_eq_self] at this; exact this
  have hmov := coeff_eq_lam_mul_of_ne_zero_of_mem_adjoin hp (Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.pBasisAndCoeffBoundOfMinorNeZero k) i.toRingHom s δ θ g σv hG hlD hg hch hj T O.toSubring hAO hlO hljO hQO
    N τ.toRingHom rfl id0 (fun a => hτ' a) fixT
  refine ⟨⟨N, τ, id0, T, ε, fixT⟩, rfl, rfl, fixT, hAlg, hGrp, ⟨rfl, hε, ⟨fun a => i (τB a), fun a => hAO _ (hτA a), ?_, hτ'⟩⟩, ?_, hO3, hmov,
    ⟨fun a => i (τB a), fun a => ⟨τB a, hτA a, hτR a, rfl⟩, ?_, hτ'⟩⟩
  · rw [hLk, ← hKk]; exact hsn
  · refine ⟨hAlg.1, fun f hf n => ?_⟩
    obtain ⟨h, P, G, hh, hP, h0, hG', he⟩ := hAlg.2.2.1 f hf n
    refine ⟨h, P, hh, hP, by rw [MvPolynomial.constantCoeff_eq]; exact h0, fun β => ⟨coeff β G, hG' β, ?_⟩⟩
    rw [he, coeff_C_mul]
  · rw [hLk, ← hKk]; exact hsn
end
end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.NullChartFamily

end

section
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.NullChartFamily
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes

variable {k : Type u} [Field k]

theorem exists_dominated_point_of_mem_spec_chart {B C : LocalizedFrame k} {i : B.K →ₐ[k] C.K} {lam : C.K} {N₁ : ℕ} (hcube : IsCubeOneVariable B C i lam N₁)
    {F' : TorusVarietyWithBoundary k C.K C.j} {c' : PresentationChain F' F'.X} {sl : IdealSheaf k C.K} (hloc : IsLocalization C.F F' C.c c' sl)
    (hsub : F'.X ⊆ normalizedBlowup C.F.X sl) {A : Subalgebra k B.K} (hAX : spec A ⊆ B.F.X) {ϖ : B.K}
    (hϖ : ∀ y ∈ spec A, B.F.π y = spanIn y {ϖ}) {O : Subalgebra k C.K} (hAO : ∀ a ∈ A, i a ∈ O)
    (hOX : spec O ⊆ F'.X) {R : Subalgebra k C.K} (hR : R ∈ spec O) :
    Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsLocalSubalgebra R ∧ O ≤ R ∧ R ∈ F'.X ∧
    (∀ {σ : Type} (τ : C.K →+* MvPowerSeries σ C.K), (∀ f, constantCoeff (τ f) = f) →
      (∀ f ∈ O, ∀ d, coeff d (τ f) ∈ O) → ∀ f ∈ R, ∀ d, coeff d (τ f) ∈ R) ∧
    ∃ x ∈ spec A, Dominates (R.comap i) x ∧ (∀ x' ∈ B.F.X, Dominates (R.comap i) x' → x' = x) ∧
      (∀ y ∈ x, ∃ a ∈ A, ∃ b ∈ A, IsUnitIn R (i b) ∧ y = a / b) ∧ pullback F'.X F'.π R = spanIn R {i ϖ} ∧
      (∀ I : IdealSheaf k B.K, pullback C.F.X (pullbackIdeal i B.F.X I) R = spanIn R (i '' I x)) ∧ ϖ ∈ pullback B.F.X B.F.π x := by
  have hB := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.subalgebraSpec_properties k
  have hV := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.varietyProperties_of_subalgebraSpecProperties (k := k) hB (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.homogeneousDecomposition_of_spec (k := k) hB)
  have h1 := hB.spec_iff.1 hR
  refine ⟨h1.1, h1.2.1, hOX hR, fun τ h0 hk => Desingularization.LogResolution.PBasisDegree.DominationNormalizedBlowup.coeff_mem_of_mem_spec hB τ h0 hk hR, ?_⟩
  exact Desingularization.LogResolution.PBasisDegree.DominationNormalizedBlowup.exists_dominated_point_of_mem_space hB hV hcube hloc hsub hAX hϖ (hOX hR) h1.1 fun a ha => h1.2.1 (hAO a ha)

theorem exists_coeff_expansion_sub_C_eq_lam_mul {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L] (i : K →ₐ[k] L)
    (A : Subalgebra k K) (O R : Subalgebra k L) (hOR : O ≤ R) (hAO : ∀ a ∈ A, i a ∈ O) (P : LocalPresentation k L) (lam : L)
    (hkeep : ∀ f ∈ R, ∀ d, coeff d (P.τ f) ∈ R)
    (hA : ∀ f ∈ A, ∀ d, d ≠ 0 → ∃ o ∈ O, coeff d (P.τ (i f)) = lam * o)
    (x : Subalgebra k K) (hx : ∀ y ∈ x, ∃ a ∈ A, ∃ b ∈ A, IsUnitIn R (i b) ∧ y = a / b) :
    ∀ y ∈ x, ∀ d, ∃ r ∈ R, coeff d (P.τ (i y) - C (i y)) = lam * r := by
  classical
  intro y hy d
  by_cases hd : d = 0
  · refine ⟨0, R.zero_mem, ?_⟩
    subst hd
    rw [mul_zero, map_sub, coeff_zero_eq_constantCoeff_apply, P.id0, coeff_zero_C, sub_self]
  obtain ⟨a, ha, b, hb, hU, rfl⟩ := hx y hy
  have hmA : ∀ f ∈ A, ∀ d, d ≠ 0 → ∃ r ∈ R, coeff d (P.τ.toRingHom (i f)) = lam * r := by
    intro f hf d hd
    obtain ⟨o, ho, e⟩ := hA f hf d hd
    exact ⟨o, hOR ho, e⟩
  obtain ⟨r, hr, e⟩ := PresentationCommutation.coeff_div_eq_mul_of_coeff_eq_mul R lam P.τ.toRingHom hkeep (hOR (hAO a ha)) hU.2.1 hU.2.2
    (hmA a ha) (hmA b hb) P.id0 d hd
  refine ⟨r, hr, ?_⟩
  rw [map_sub, coeff_C, if_neg hd, sub_zero, map_div₀]
  exact e

theorem exists_isReparametrization_of_pBasis (p : ℕ) [Fact p.Prime] {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L] [CharP L p]
    (i : K →ₐ[k] L) (R : Subalgebra k L) (P P' : LocalPresentation k L) (lam : L) (hl0 : lam ≠ 0) (hN : P'.N = P.N)
    (τ : Fin P.N → L) (τ' : Fin P'.N → L)
    (hb : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Fin.snoc τ lam : Fin (P.N + 1) → L))
    (hb' : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Fin.snoc τ' lam : Fin (P'.N + 1) → L))
    (hτ : ∀ a, P.τ (τ a) = C (τ a) + C lam * X a) (hτ' : ∀ a, P'.τ (τ' a) = C (τ' a) + C lam * X a)
    (hl : P.τ lam = C lam) (hl' : P'.τ lam = C lam) (x : Subalgebra k K)
    (hτx : ∀ a, ∃ y ∈ x, τ a = i y) (hτx' : ∀ a, ∃ y ∈ x, τ' a = i y)
    (hmv : ∀ y ∈ x, ∀ d, ∃ r ∈ R, coeff d (P'.τ (i y) - C (i y)) = lam * r)
    (hmv' : ∀ y ∈ x, ∀ d, ∃ r ∈ R, coeff d (P.τ (i y) - C (i y)) = lam * r) :
    ∃ c, IsReparametrization R c ∧ ∀ f, P'.τ f = subst c (P.τ f) := by
  refine PresentationCommutation.exists_isReparametrization_of_null p R P P' lam hl0 hN τ τ' hb hb' hτ hτ' hl hl' (fun a d => ?_) (fun a d => ?_)
  · obtain ⟨y, hy, e⟩ := hτx a; rw [e]; exact hmv y hy d
  · obtain ⟨y, hy, e⟩ := hτx' a; rw [e]; exact hmv' y hy d

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.NullChartFamily

end

section
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.NullChartFamily
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes

section
variable {k : Type u} [Field k]

theorem ne_zero_of_boundaryIdeal_eq_spanIn {K : Type u} [Field K] [Algebra k K] {j : ℕ} (F : TorusVarietyWithBoundary k K j) {A : Subalgebra k K}
    (hA : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart A) (hAX : spec A ⊆ F.X) {ϖ : K} (hϖ : ∀ R' ∈ spec A, F.π R' = spanIn R' {ϖ}) : ϖ ≠ 0 := by
  intro h0
  obtain ⟨S, -, -, ⟨f, hfS, hf0⟩, hS⟩ := F.idl A hA hAX
  have hR : localizationAt A ⊥ ∈ spec A := ⟨⊥, Ideal.isPrime_bot, rfl⟩
  have h1 : f ∈ spanIn (localizationAt A ⊥) S := Submodule.subset_span hfS
  rw [← hS _ hR, hϖ _ hR, h0] at h1
  have : f ∈ (Submodule.span (localizationAt A ⊥) ({0} : Set K) : Set K) := h1
  rw [Submodule.span_singleton_eq_bot.2 rfl] at this
  exact hf0 this
end

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.NullChartFamily

end

section
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.NullChartFamily
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes

variable {k : Type u} [Field k]

structure NullChartData {e : ℕ} (δ : Fin e → Derivation ℤ k k) (D M N₁ : ℕ) (B C : LocalizedFrame k) (i : B.K →ₐ[k] C.K)
    (lam : C.K) (F' : TorusVarietyWithBoundary k C.K C.j) (A : Subalgebra k B.K) (ϖ j : B.K) (O : Subalgebra k C.K) (P : LocalPresentation k C.K) :
    Prop where
  chartA : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart A
  specA : spec A ⊆ B.F.X
  hπ : ∀ R' ∈ spec A, B.F.π R' = spanIn R' {ϖ}
  ϖA : ϖ ∈ A
  ϖhom : ∃ w, ϖ ∈ B.F.G.pc w
  jA : j ∈ A
  AO : ∀ a ∈ A, i a ∈ O
  lamO : lam ∈ O
  lam0 : lam ≠ 0
  j0 : j ≠ 0
  ϖ0 : ϖ ≠ 0
  rO : lam / (i j ^ 2 * i ϖ ^ M) ∈ O
  cubeO : i ϖ ^ N₁ / lam ∈ O
  JJ : ∀ R ∈ spec O, pullback C.F.X (pullbackIdeal i B.F.X (jacobianIdeal δ D)) R = spanIn R {i j}
  OX : spec O ⊆ F'.X
  chartO : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart O
  presentation_numVars_eq : P.N = D
  presentation_param_eq : P.T = lam
  Pl : P.τ lam = MvPowerSeries.C lam
  Palg : P.IsAdaptedToChart O
  Pgrp : P.IsGroupLaw
  nullP : IsNullPresentation O P lam
  conv : HasPolynomialApproximation P O
  mov : ∀ f ∈ A, ∀ d : Fin P.N →₀ ℕ, d ≠ 0 → ∃ o ∈ O, coeff d (P.τ (i f)) = lam * o
  basis : ∃ τ : Fin P.N → C.K, (∀ a, ∃ b ∈ A, (∃ w, b ∈ B.F.G.pc w) ∧ τ a = i b) ∧
    Desingularization.LogResolution.ThickLocalUniformization.IsPBasis (ringExpChar C.K) (Fin.snoc τ lam : Fin (P.N + 1) → C.K) ∧
    ∀ a, P.τ (τ a) = MvPowerSeries.C (τ a) + MvPowerSeries.C lam * X a

theorem algebraMap_mem_component_zero {K : Type u} [Field K] [Algebra k K] {j : ℕ} (G : TorusGrading k K j) (c : k) :
    algebraMap k K c ∈ G.pc 0 := by
  rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ c G.one

theorem exists_nullChartData (hp : (ringExpChar k).Prime) (hNF : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizationFinite k) {e : ℕ} (s : Fin e → k)
    (δ : Fin e → Derivation ℤ k k) {D M N₁ : ℕ} {B C : LocalizedFrame k} (i : B.K →ₐ[k] C.K) (lam : C.K)
    (F' : TorusVarietyWithBoundary k C.K C.j) {q l : ℕ} (θ : Fin q → B.K) (g : Fin l → MvPolynomial (Fin q) k)
    (σv : Fin l ⊕ Fin D ≃ Fin q ⊕ Fin e) (ϖ : B.K) (hG : IsPBasisWithDualDerivations B.K s δ D) (hM : 2 ≤ M)
    (htr : Transcendental i.fieldRange lam) (htop : IntermediateField.adjoin k (Set.range i ∪ {lam}) = ⊤)
    (hA : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart (Algebra.adjoin k (Set.range θ))) (hAX : spec (Algebra.adjoin k (Set.range θ)) ⊆ B.F.X)
    (hθh : ∀ a, ∃ w, θ a ∈ B.F.G.pc w) (hϖh : ∃ w, ϖ ∈ B.F.G.pc w) (hϖA : ϖ ∈ Algebra.adjoin k (Set.range θ))
    (hπ : ∀ R' ∈ spec (Algebra.adjoin k (Set.range θ)), B.F.π R' = spanIn R' {ϖ})
    (hg : ∀ a, MvPolynomial.aeval θ (g a) = 0) (hlD : l + D = q + e)
    (hj : ((jacobianAt δ θ g).submatrix id (fun a => σv (Sum.inl a))).det ≠ 0)
    (hJJ : ∀ R ∈ spec (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalization (nullChartSubalgebra k δ D M N₁ i θ
      ((jacobianAt δ θ g).submatrix id (fun a => σv (Sum.inl a))).det ϖ lam)),
      pullback C.space (pullbackIdeal i B.space (jacobianIdeal δ D)) R = spanIn R {i ((jacobianAt δ θ g).submatrix id (fun a => σv (Sum.inl a))).det})
    (hOX : spec (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalization (nullChartSubalgebra k δ D M N₁ i θ
      ((jacobianAt δ θ g).submatrix id (fun a => σv (Sum.inl a))).det ϖ lam)) ⊆ F'.X) :
    ∃ P, NullChartData δ D M N₁ B C i lam F' (Algebra.adjoin k (Set.range θ)) ϖ
      ((jacobianAt δ θ g).submatrix id (fun a => σv (Sum.inl a))).det
      (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalization (nullChartSubalgebra k δ D M N₁ i θ
        ((jacobianAt δ θ g).submatrix id (fun a => σv (Sum.inl a))).det ϖ lam)) P := by
  have hϖ0 := ne_zero_of_boundaryIdeal_eq_spanIn B.F hA hAX hπ
  obtain ⟨P, hN, hT, hl, hAlg, hGrp, hNull, hConv, hO, hmov, τ, hτA, hb, hτ⟩ :=
    exists_isNullPresentation_on_chart hp hNF i M N₁ s δ θ g σv ϖ lam hG hlD hg hA hj hϖA hϖ0 hM htr htop
  obtain ⟨hAO, -, hlO, hrO, hcO⟩ := generators_mem_normalization_nullChartSubalgebra δ D M N₁ i θ
    ((jacobianAt δ θ g).submatrix id (fun a => σv (Sum.inl a))).det ϖ lam
  refine ⟨P, ⟨hA, hAX, hπ, hϖA, hϖh, NullChart.JacobianAndPBasis.det_submatrix_jacobianAt_mem_adjoin_range δ θ g _, hAO, hlO, fun h => htr (by rw [h]; exact isAlgebraic_zero), hj, hϖ0, hrO, hcO, hJJ, hOX, hO, hN, hT, hl,
    hAlg, hGrp, hNull, hConv, hmov, τ, fun a => ?_, hb, hτ⟩⟩
  obtain ⟨b, hbA, hbr, e⟩ := hτA a
  refine ⟨b, hbA, ?_, e⟩
  rcases hbr with ⟨c, rfl⟩ | ⟨c, rfl⟩
  · exact hθh c
  · exact ⟨0, algebraMap_mem_component_zero B.F.G c⟩

section
variable {e : ℕ} {δ : Fin e → Derivation ℤ k k} {D M N₁ : ℕ} {B C : LocalizedFrame k} {i : B.K →ₐ[k] C.K} {lam : C.K}
  {F' : TorusVarietyWithBoundary k C.K C.j} {ι : Type} {A : ι → Subalgebra k B.K} {ϖ jj : ι → B.K} {O : ι → Subalgebra k C.K}
  {P : ι → LocalPresentation k C.K}

theorem exists_dominated_point_of_mem_spec_nullChartData {N₁' : ℕ} (hcube : IsCubeOneVariable B C i lam N₁') {c' : PresentationChain F' F'.X} {sl : IdealSheaf k C.K}
    (hloc : IsLocalization C.F F' C.c c' sl) (hsub : F'.X ⊆ normalizedBlowup C.F.X sl) {Aa : Subalgebra k B.K} {ϖa ja : B.K}
    {Oa : Subalgebra k C.K} {Pa : LocalPresentation k C.K} (hd : NullChartData δ D M N₁ B C i lam F' Aa ϖa ja Oa Pa)
    {R : Subalgebra k C.K} (hR : R ∈ spec Oa) :
    Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsLocalSubalgebra R ∧ Oa ≤ R ∧ R ∈ F'.X ∧ (∀ f ∈ R, ∀ d, coeff d (Pa.τ f) ∈ R) ∧
    ∃ x ∈ spec Aa, Dominates (R.comap i) x ∧ (∀ x' ∈ B.F.X, Dominates (R.comap i) x' → x' = x) ∧ Aa ≤ x ∧
      (∀ y ∈ x, ∀ d, ∃ r ∈ R, coeff d (Pa.τ (i y) - MvPowerSeries.C (i y)) = lam * r) ∧
      pullback F'.X F'.π R = spanIn R {i ϖa} ∧
      (∀ I : IdealSheaf k B.K, pullback C.F.X (pullbackIdeal i B.F.X I) R = spanIn R (i '' I x)) ∧ ϖa ∈ pullback B.F.X B.F.π x := by
  have hB := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.subalgebraSpec_properties k
  obtain ⟨hRl, hOR, hRF, hkeep, x, hx, hdom, huniq, hfr, hpi, hpull, hϖx⟩ :=
    exists_dominated_point_of_mem_spec_chart hcube hloc hsub hd.specA hd.hπ hd.AO hd.OX hR
  have hkR := hkeep Pa.τ.toRingHom Pa.id0 (fun f hf d => hd.Palg.2.1 f hf d)
  refine ⟨hRl, hOR, hRF, hkR, x, hx, hdom, huniq, (hB.spec_iff.1 hx).2.1,
    exists_coeff_expansion_sub_C_eq_lam_mul i Aa Oa R hOR hd.AO Pa lam hkR hd.mov x hfr, hpi, hpull, hϖx⟩

theorem radius_eq_and_exists_isReparametrization (hp : (ringExpChar k).Prime) {N₁' : ℕ} (hcube : IsCubeOneVariable B C i lam N₁') {c' : PresentationChain F' F'.X}
    {sl : IdealSheaf k C.K} (hloc : IsLocalization C.F F' C.c c' sl) (hsub : F'.X ⊆ normalizedBlowup C.F.X sl)
    (hd : ∀ t, NullChartData δ D M N₁ B C i lam F' (A t) (ϖ t) (jj t) (O t) (P t)) :
    ∀ t u, ∀ R ∈ spec (O t) ∩ spec (O u), (P t).T = (P u).T ∧
      ∃ c, IsReparametrization R c ∧ ∀ f, (P u).τ f = subst c ((P t).τ f) := by
  intro t u R ⟨hRt, hRu⟩
  refine ⟨(hd t).presentation_param_eq.trans (hd u).presentation_param_eq.symm, ?_⟩
  obtain ⟨-, -, -, -, xt, hxt, hdt, -, hAt, hmt, -⟩ := exists_dominated_point_of_mem_spec_nullChartData hcube hloc hsub (hd t) hRt
  obtain ⟨-, -, -, -, xu, -, -, huu, hAu, hmu, -⟩ := exists_dominated_point_of_mem_spec_nullChartData hcube hloc hsub (hd u) hRu
  have hxeq : xt = xu := huu xt ((hd t).specA hxt) hdt
  subst hxeq
  obtain ⟨-, -, -, hcL⟩ := ringExpChar_eq_and_charP_of_prime (K := B.K) (L := C.K) hp
  have hLk : ringExpChar C.K = ringExpChar k := (ringExpChar_eq_and_charP_of_prime (K := B.K) (L := C.K) hp).2.1
  haveI : Fact (ringExpChar C.K).Prime := ⟨hLk ▸ hp⟩
  haveI : CharP C.K (ringExpChar C.K) := hLk ▸ hcL
  have hl0 : lam ≠ 0 := (hd t).lam0
  obtain ⟨τ, hτA, hb, hτ⟩ := (hd t).basis
  obtain ⟨τ', hτA', hb', hτ'⟩ := (hd u).basis
  exact exists_isReparametrization_of_pBasis (ringExpChar C.K) i R (P t) (P u) lam hl0 ((hd u).presentation_numVars_eq.trans (hd t).presentation_numVars_eq.symm) τ τ' hb hb' hτ hτ'
    (hd t).Pl (hd u).Pl xt (fun a => by obtain ⟨b, hb, -, e⟩ := hτA a; exact ⟨b, hAt hb, e⟩)
    (fun a => by obtain ⟨b, hb, -, e⟩ := hτA' a; exact ⟨b, hAu hb, e⟩) hmu hmt
end

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.NullChartFamily

end

section
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.NullChartFamily
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes

variable {k : Type u} [Field k]

section
variable {L : Type u} [Field L] [Algebra k L]

theorem mem_spanIn_iff_mem_span (R : Subalgebra k L) (S : Set L) (x : L) :
    x ∈ spanIn R S ↔ x ∈ Submodule.span R S := Iff.rfl

theorem coeff_mem_spanIn_of_mem_spanIn {σ : Type} (R : Subalgebra k L) (τ : L →+* MvPowerSeries σ L)
    (hkeep : ∀ f ∈ R, ∀ d, coeff d (τ f) ∈ R) (S : Set L)
    (hS : ∀ s ∈ S, ∀ d, coeff d (τ s) ∈ spanIn R S) :
    ∀ f ∈ spanIn R S, ∀ d, coeff d (τ f) ∈ spanIn R S := by
  classical
  intro f hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact hS x hx
  | zero => intro d; simp only [map_zero, _root_.map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => intro d; rw [map_add, map_add]; exact Submodule.add_mem _ (hx d) (hy d)
  | smul r x _ hx =>
    intro d
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul, coeff_mul]
    refine Submodule.sum_mem _ fun pq _ => ?_
    have h1 : coeff pq.1 (τ r) ∈ R := hkeep r r.2 pq.1
    have := Submodule.smul_mem (Submodule.span R S) (⟨_, h1⟩ : R) (hx pq.2)
    rwa [Subalgebra.smul_def, smul_eq_mul] at this

theorem spanIn_subset_integralClosureIdeal (R : Subalgebra k L) (I : Set L) : spanIn R I ⊆ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (spanIn R I) := by
  intro f hf
  refine ⟨1, fun n => if n = 1 then -f else 0, one_pos, fun n => ?_, ?_⟩
  · by_cases h : n = 1
    · subst h; simp only [if_pos rfl, pow_one]
      exact Submodule.neg_mem _ (Submodule.subset_span hf)
    · simp only [if_neg h]; exact Submodule.zero_mem _
  · simp

theorem coeff_mem_spanIn_singleton_of_sub_C_mem {σ : Type} (R : Subalgebra k L) (τ : L →+* MvPowerSeries σ L)
    {g lam : L} (hmv : ∀ d, ∃ r ∈ R, coeff d (τ g - C g) = lam * r) (hl : lam ∈ spanIn R {g}) :
    ∀ d, coeff d (τ g) ∈ spanIn R {g} := by
  classical
  intro d
  obtain ⟨r, hr, e⟩ := hmv d
  have : coeff d (τ g) = coeff d (τ g - C g) + coeff d (C g) := by rw [map_sub]; ring
  rw [this, e, coeff_C]
  refine Submodule.add_mem _ ?_ ?_
  · have := Submodule.smul_mem (Submodule.span R ({g} : Set L)) (⟨r, hr⟩ : R) hl
    rwa [Subalgebra.smul_def, smul_eq_mul, mul_comm] at this
  · split_ifs
    · exact Submodule.subset_span rfl
    · exact Submodule.zero_mem _
end

section
variable {e : ℕ} {δ : Fin e → Derivation ℤ k k} {D M N₁ : ℕ} {B C : LocalizedFrame k} {i : B.K →ₐ[k] C.K} {lam : C.K}
  {F' : TorusVarietyWithBoundary k C.K C.j} {A : Subalgebra k B.K} {ϖ j : B.K} {O : Subalgebra k C.K} {P : LocalPresentation k C.K}

theorem mem_spanIn_singleton_of_eq_mul {L : Type u} [Field L] [Algebra k L] {R : Subalgebra k L} {r x g : L} (hr : r ∈ R)
    (e : x = r * g) : x ∈ spanIn R {g} := by
  rw [mem_spanIn_iff_mem_span, Submodule.mem_span_singleton]
  exact ⟨⟨r, hr⟩, by rw [Subalgebra.smul_def, smul_eq_mul, e]⟩

theorem lam_mem_spanIn_and_pow_varpi_mem_spanIn (hd : NullChartData δ D M N₁ B C i lam F' A ϖ j O P) (hM : 1 ≤ M) {R : Subalgebra k C.K}
    (hOR : O ≤ R) :
    lam ∈ spanIn R {i ϖ ^ (M - 1)} ∧ lam ∈ spanIn R {i ϖ} ∧ lam ∈ spanIn R {i j} ∧
      i ϖ ^ N₁ ∈ spanIn R {lam} := by
  have hϖ : i ϖ ∈ R := hOR (hd.AO _ hd.ϖA)
  have hj : i j ∈ R := hOR (hd.AO _ hd.jA)
  have hr : lam / (i j ^ 2 * i ϖ ^ M) ∈ R := hOR hd.rO
  have hc : i ϖ ^ N₁ / lam ∈ R := hOR hd.cubeO
  have hj0 : i j ≠ 0 := (map_ne_zero _).2 hd.j0
  have hϖ0 : i ϖ ≠ 0 := (map_ne_zero _).2 hd.ϖ0
  have e0 : lam = lam / (i j ^ 2 * i ϖ ^ M) * (i j ^ 2 * i ϖ ^ M) := by field_simp
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  refine ⟨mem_spanIn_singleton_of_eq_mul (R.mul_mem (R.mul_mem hr (R.pow_mem hj 2)) hϖ) (by field_simp; try ring),
    mem_spanIn_singleton_of_eq_mul (R.mul_mem (R.mul_mem hr (R.pow_mem hj 2)) (R.pow_mem hϖ m)) (by field_simp; try ring),
    mem_spanIn_singleton_of_eq_mul (R.mul_mem (R.mul_mem hr hj) (R.pow_mem hϖ (m + 1))) (by field_simp; try ring),
    mem_spanIn_singleton_of_eq_mul hc (by field_simp [hd.lam0])⟩
end

section
variable {e : ℕ} {δ : Fin e → Derivation ℤ k k} {D M N₁ : ℕ} {B C : LocalizedFrame k} {i : B.K →ₐ[k] C.K} {lam : C.K}
  {F' : TorusVarietyWithBoundary k C.K C.j} {A : Subalgebra k B.K} {ϖ j : B.K} {O : Subalgebra k C.K} {P : LocalPresentation k C.K}
  {N₁' : ℕ} {c' : PresentationChain F' F'.X} {sl : IdealSheaf k C.K}

theorem hasCoeffsIn_integralClosureIdeal_and_mem_monomials (hcube : IsCubeOneVariable B C i lam N₁') (hloc : IsLocalization C.F F' C.c c' sl) (hsub : F'.X ⊆ normalizedBlowup C.F.X sl)
    (hd : NullChartData δ D M N₁ B C i lam F' A ϖ j O P) (hM : 1 ≤ M) {R : Subalgebra k C.K} (hR : R ∈ spec O) :
    (∀ f ∈ pullback F'.X F'.π R, HasCoeffsIn (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (pullback F'.X F'.π R)) (P.τ f)) ∧ lam ∈ monomials (pullback F'.X F'.π) R := by
  obtain ⟨-, hOR, -, hkR, x, -, -, -, hAx, hmv, hpi, -⟩ := exists_dominated_point_of_mem_spec_nullChartData hcube hloc hsub hd hR
  obtain ⟨-, hl1, -, hlN⟩ := lam_mem_spanIn_and_pow_varpi_mem_spanIn hd hM hOR
  rw [hpi]
  refine ⟨fun f hf d => spanIn_subset_integralClosureIdeal R _ ?_, hOR hd.lamO, hd.lam0, fun f hf => ?_⟩
  · exact coeff_mem_spanIn_of_mem_spanIn R P.τ.toRingHom hkR {i ϖ}
      (fun s hs => by rw [Set.mem_singleton_iff.1 hs]; exact coeff_mem_spanIn_singleton_of_sub_C_mem R P.τ.toRingHom (hmv ϖ (hAx hd.ϖA)) hl1)
      f hf d
  · rw [hpi, mem_spanIn_iff_mem_span, Submodule.mem_span_singleton] at hf
    obtain ⟨r, rfl⟩ := hf
    refine ⟨R.mul_mem r.2 (hOR (hd.AO _ hd.ϖA)), N₁, ?_⟩
    rw [Subalgebra.smul_def, smul_eq_mul, mul_pow]
    rw [mem_spanIn_iff_mem_span, Submodule.mem_span_singleton] at hlN ⊢
    obtain ⟨a, ha⟩ := hlN
    refine ⟨r ^ N₁ * a, ?_⟩
    rw [mul_smul, ha, Subalgebra.smul_def, smul_eq_mul]; push_cast; ring

theorem preserves_pullback_jacobianIdeal (hcube : IsCubeOneVariable B C i lam N₁') (hloc : IsLocalization C.F F' C.c c' sl) (hsub : F'.X ⊆ normalizedBlowup C.F.X sl)
    (hd : NullChartData δ D M N₁ B C i lam F' A ϖ j O P) (hM : 1 ≤ M) {R : Subalgebra k C.K} (hR : R ∈ spec O) :
    Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.Preserves P.τ (pullback C.F.X (pullbackIdeal i B.F.X (jacobianIdeal δ D)) R) := by
  obtain ⟨-, hOR, -, hkR, x, -, -, -, hAx, hmv, -⟩ := exists_dominated_point_of_mem_spec_nullChartData hcube hloc hsub hd hR
  obtain ⟨-, -, hlj, -⟩ := lam_mem_spanIn_and_pow_varpi_mem_spanIn hd hM hOR
  rw [hd.JJ R hR]
  intro f hf d
  exact coeff_mem_spanIn_of_mem_spanIn R P.τ.toRingHom hkR {i j}
    (fun s hs => by rw [Set.mem_singleton_iff.1 hs]; exact coeff_mem_spanIn_singleton_of_sub_C_mem R P.τ.toRingHom (hmv j (hAx hd.jA)) hlj) f hf d

theorem hasCoeffsIn_pullback_of_powIdeal_le (hcube : IsCubeOneVariable B C i lam N₁') (hloc : IsLocalization C.F F' C.c c' sl) (hsub : F'.X ⊆ normalizedBlowup C.F.X sl)
    (hd : NullChartData δ D M N₁ B C i lam F' A ϖ j O P) (hM : 1 ≤ M) {R : Subalgebra k C.K} (hR : R ∈ spec O)
    (I : IdealSheaf k B.K) (hIx : ∀ x ∈ spec A, I x ⊆ x) (hI : ∀ x ∈ B.F.X, powIdeal B.boundaryIdeal (M - 1) x ⊆ I x) :
    ∀ f ∈ pullback C.F.X (pullbackIdeal i B.F.X I) R, HasCoeffsIn (pullback C.F.X (pullbackIdeal i B.F.X I) R) (P.τ f) := by
  obtain ⟨-, hOR, -, hkR, x, hx, -, -, -, hmv, -, hpull, hϖx⟩ := exists_dominated_point_of_mem_spec_nullChartData hcube hloc hsub hd hR
  obtain ⟨hlM, -⟩ := lam_mem_spanIn_and_pow_varpi_mem_spanIn hd hM hOR
  rw [hpull]
  intro f hf d
  refine coeff_mem_spanIn_of_mem_spanIn R P.τ.toRingHom hkR _ (fun s hs d => ?_) f hf d
  obtain ⟨y, hy, rfl⟩ := hs
  obtain ⟨r, hr, e⟩ := hmv y (hIx x hx hy) d
  have hlS : lam ∈ spanIn R (i '' I x) := by
    have h1 : ϖ ^ (M - 1) ∈ I x := hI x (hd.specA hx) (Desingularization.LogResolution.PBasisDegree.DominationNormalizedBlowup.pow_mem_powIdeal hϖx (M - 1))
    have h2 : i ϖ ^ (M - 1) ∈ spanIn R (i '' I x) := by
      rw [← map_pow]; exact Submodule.subset_span ⟨_, h1, rfl⟩
    exact (Desingularization.LogResolution.PBasisDegree.DominationNormalizedBlowup.spanIn_subset_of_le le_rfl (Set.singleton_subset_iff.2 h2)) hlM
  have : coeff d (P.τ (i y)) = lam * r + coeff d (MvPowerSeries.C (i y)) := by rw [← e, map_sub]; ring
  rw [show (P.τ.toRingHom (i y)) = P.τ (i y) from rfl, this, coeff_C]
  refine Submodule.add_mem _ ?_ ?_
  · have := Submodule.smul_mem (Submodule.span R (i '' I x)) (⟨r, hr⟩ : R) hlS
    rwa [Subalgebra.smul_def, smul_eq_mul, mul_comm] at this
  · split_ifs
    · exact Submodule.subset_span ⟨y, hy, rfl⟩
    · exact Submodule.zero_mem _

theorem isUnitMultiple (hd : NullChartData δ D M N₁ B C i lam F' A ϖ j O P) :
    Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.IsUnitMultiple (O : Set C.K) P.τ lam := by
  refine ⟨1, fun d => ?_, by simp, by rw [hd.Pl, mul_one]⟩
  rw [coeff_one]; split_ifs
  · exact O.one_mem
  · exact O.zero_mem
end

section
theorem exists_eq_presentation_of_mem_presentationsAt {K : Type u} [Field K] [Algebra k K] {V : BirationalSpace k K} (hV : IsNormalSeparatedVariety V) (m : PresentationFamily V)
    {R : Subalgebra k K} (hR : R ∈ V) {p : LocalPresentation k K} (hp : p ∈ m.presentationsAt R) : ∃ t, p = m.p t ∧ R ∈ spec (m.A t) := by
  have hB := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.subalgebraSpec_properties k
  have hVar := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.varietyProperties_of_subalgebraSpecProperties (k := k) hB (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.homogeneousDecomposition_of_spec (k := k) hB)
  obtain ⟨t, rfl, R₀, hR₀, hdom⟩ := hp
  obtain ⟨A', -, hRA, -⟩ := hVar.pt hV hR
  have hRl := (hB.spec_iff.1 hRA).1
  have e : R = R₀ := hVar.dom_eq hV hR ((m.chart t).2.1 hR₀) hRl (Desingularization.LogResolution.PBasisDegree.DominationNormalizedBlowup.dominates_refl R) hdom
  exact ⟨t, rfl, e ▸ hR₀⟩
end

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.NullChartFamily

end

section
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.NullChartFamily
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes

variable {k : Type u} [Field k]

theorem isLocalSubalgebra_of_mem_space {K : Type u} [Field K] [Algebra k K] {j : ℕ} (F : TorusVarietyWithBoundary k K j) {R : Subalgebra k K}
    (hR : R ∈ F.X) : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsLocalSubalgebra R := by
  have hB := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.subalgebraSpec_properties k
  have hVar := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.varietyProperties_of_subalgebraSpecProperties (k := k) hB (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.homogeneousDecomposition_of_spec (k := k) hB)
  obtain ⟨A', -, hRA, -⟩ := hVar.pt F.var hR
  exact (hB.spec_iff.1 hRA).1

theorem pullback_boundaryIdeal_eq_of_mem_space {K : Type u} [Field K] [Algebra k K] {j : ℕ} (F' : TorusVarietyWithBoundary k K j) (π : IdealSheaf k K)
    (hπ : ∀ R ∈ F'.X, ∃ S, F'.π R = spanIn R S) {R : Subalgebra k K} (hR : R ∈ F'.X) :
    pullback F'.X F'.π R = F'.π R := by
  have hB := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.subalgebraSpec_properties k
  have hVar := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.varietyProperties_of_subalgebraSpecProperties (k := k) hB (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.homogeneousDecomposition_of_spec (k := k) hB)
  have hRl := isLocalSubalgebra_of_mem_space F' hR
  have e : {f | ∃ R' ∈ F'.X, Dominates R R' ∧ f ∈ F'.π R'} = F'.π R := by
    ext f; constructor
    · rintro ⟨R', hR', hd, hf⟩
      rwa [hVar.dom_eq F'.var hR hR' hRl (Desingularization.LogResolution.PBasisDegree.DominationNormalizedBlowup.dominates_refl R) hd]
    · intro hf; exact ⟨R, hR, Desingularization.LogResolution.PBasisDegree.DominationNormalizedBlowup.dominates_refl R, hf⟩
  obtain ⟨S, hS⟩ := hπ R hR
  show spanIn R _ = _
  rw [e, hS]
  exact congrArg (fun x : Submodule R K => (x : Set K)) (Submodule.span_eq _)

variable {e : ℕ} {δ : Fin e → Derivation ℤ k k} {D M N₁ : ℕ} {B C : LocalizedFrame k} {i : B.K →ₐ[k] C.K} {lam : C.K}
  {F' : TorusVarietyWithBoundary k C.K C.j} {A : Subalgebra k B.K} {ϖ j : B.K} {O : Subalgebra k C.K} {P : LocalPresentation k C.K}
  {N₁' : ℕ} {c' : PresentationChain F' F'.X} {sl : IdealSheaf k C.K}

theorem exists_coord_weight_zero_and_lam_weight_one (hcube : IsCubeOneVariable B C i lam N₁') (hloc : IsLocalization C.F F' C.c c' sl) :
    ∃ s0' : Fin C.j, (∀ b w, b ∈ B.F.G.pc w → ∃ w', i b ∈ F'.G.pc w' ∧ w' s0' = 0) ∧
      ∃ w, lam ∈ F'.G.pc w ∧ w s0' = 1 := by
  obtain ⟨σ, hσ⟩ := hcube.wt
  refine ⟨σ.symm (Sum.inr ()), fun b w hb => ⟨fun c => Sum.elim w (fun _ => (0 : ℤ)) (σ c), ?_, ?_⟩,
    ⟨fun c => Sum.elim (0 : Fin B.j → ℤ) (fun _ => (1 : ℤ)) (σ c), ?_, ?_⟩⟩
  · have := hσ w (fun _ => 0) b hb
    simpa [hloc.G_eq] using this
  · simp
  · have := hσ 0 (fun _ => 1) 1 B.F.G.one
    simpa [hloc.G_eq] using this
  · simp

theorem isLogSubmersive_and_isRationalAt_of_isUnitIn (hChF : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ChainProperties k) (hp : (ringExpChar k).Prime) (hcube : IsCubeOneVariable B C i lam N₁')
    (hloc : IsLocalization C.F F' C.c c' sl) (hsub : F'.X ⊆ normalizedBlowup C.F.X sl)
    (hd : NullChartData δ D M N₁ B C i lam F' A ϖ j O P) (hM : 1 ≤ M) {R : Subalgebra k C.K} (hR : R ∈ spec O)
    (hU : IsUnitIn R lam) :
    IsLogSubmersive (pullback F'.X F'.π) R (wordExpansion [c'.tor, P]) ∧ IsRationalAt (pullback F'.X F'.π) R P.τ := by
  obtain ⟨hRl, hOR, hRF, hkR, x, -, -, -, -, -, hpi, -⟩ := exists_dominated_point_of_mem_spec_nullChartData hcube hloc hsub hd hR
  obtain ⟨-, hl1, -, -⟩ := lam_mem_spanIn_and_pow_varpi_mem_spanIn hd hM hOR
  have h1 : (1 : C.K) ∈ pullback F'.X F'.π R := by
    rw [hpi]
    rw [mem_spanIn_iff_mem_span, Submodule.mem_span_singleton] at hl1
    obtain ⟨r, hr⟩ := hl1
    rw [Subalgebra.smul_def, smul_eq_mul] at hr
    have hϖ0 : i ϖ ≠ 0 := (map_ne_zero _).2 hd.ϖ0
    refine mem_spanIn_singleton_of_eq_mul (R.mul_mem r.2 hU.2.2) ?_
    have hr0 : (r : C.K) ≠ 0 := fun h => hU.2.1 (by rw [← hr, h, zero_mul])
    rw [← hr]; field_simp [hU.2.1, hr0]
  have hπS : ∀ R ∈ F'.X, ∃ S, F'.π R = spanIn R S := fun R hR => ⟨_, hloc.π_eq R hR⟩
  have hps := pullback_boundaryIdeal_eq_of_mem_space F' F'.π hπS hRF
  have hgood : IsLogRegular (pullback F'.X F'.π) R := by
    have h1' : (1 : C.K) ∈ F'.π R := hps ▸ h1
    have := F'.reg R hRF h1'
    show Nonempty (LogCoordinates R (pullback F'.X F'.π R))
    rw [hps]; exact this
  obtain ⟨hKk, hLk, -, -⟩ := ringExpChar_eq_and_charP_of_prime (K := B.K) (L := C.K) hp
  have hpL : 1 < ringExpChar C.K := by rw [hLk]; exact hp.one_lt
  have htorR := (hChF.mapsCoeffsInto_of_isMember c' F'.var F'.inv hRF (Or.inl rfl)).1
  obtain ⟨τ, hτA, hb, hτ⟩ := hd.basis
  obtain ⟨s0', hw0, hw1⟩ := exists_coord_weight_zero_and_lam_weight_one hcube hloc
  obtain ⟨hN, -⟩ := c'.isTor.2.2
  have hwτ : ∀ a, ∃ w, τ a ∈ F'.G.pc w ∧ w s0' = 0 := by
    intro a
    obtain ⟨b, -, ⟨w, hw⟩, e⟩ := hτA a
    rw [e]; exact hw0 b w hw
  have hτR : ∀ a, τ a ∈ R := by
    intro a; obtain ⟨b, hbA, -, e⟩ := hτA a; rw [e]; exact hOR (hd.AO b hbA)
  have hroot : ∀ x : C.K, x ^ ringExpChar C.K ∈ R → x ∈ R :=
    Desingularization.LogResolution.PBasisDegree.FirstOrderCoefficient.mem_of_pow_ringExpChar_mem_of_integrallyClosed R (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizedBlowupProperties.isNormal_of_mem_spec (fun x hx => hd.chartO.2.2 x hx) hR) hpL
  refine ⟨Desingularization.LogResolution.PBasisDegree.FirstOrderCoefficient.isLogSubmersive_wordExpansion_of_isTorusPresentation (pullback F'.X F'.π) R P c'.tor τ lam F'.G (Fin.cast hN.symm s0') s0'
      hRl hb hτR hU hτ hd.Pl (fun f hf d => hkR f hf d) htorR c'.isTor (by simp) hwτ hw1 h1 hgood,
    Desingularization.LogResolution.PBasisDegree.FirstOrderCoefficient.isRationalAt_expansion_of_one_mem (pullback F'.X F'.π) R P c'.tor τ lam F'.G (Fin.cast hN.symm s0') s0'
      hRl hpL hb hτR hU hτ hd.Pl (fun f hf d => hkR f hf d) htorR c'.isTor (by simp) hwτ hw1 hroot h1⟩

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.NullChartFamily

end

section
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.NullChartFamily
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes

variable {k : Type u} [Field k]

theorem forall₂_exists_mem_left_of_mem_right {α β : Type*} {r : α → β → Prop} {l₁ : List α} {l₂ : List β} (h : List.Forall₂ r l₁ l₂)
    {b : β} (hb : b ∈ l₂) : ∃ a ∈ l₁, r a b := by
  induction h with
  | nil => simp at hb
  | cons hab _ ih =>
    rcases List.mem_cons.1 hb with rfl | hb'
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨a, ha, h⟩ := ih hb'; exact ⟨a, List.mem_cons_of_mem _ ha, h⟩

theorem dominates_comap {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L] (i : K →ₐ[k] L)
    {R R₀ : Subalgebra k L} (h : Dominates R R₀) : Dominates (R.comap i) (R₀.comap i) := by
  refine ⟨fun x hx => h.1 hx, fun x ⟨hx, hnu⟩ => ⟨h.1 hx, fun hu => ?_⟩⟩
  have h2 : i x ∈ nonUnitsIn R := h.2 ⟨hx, fun hu' => hnu ⟨hx, fun h0 => hu'.2.1 (by rw [h0, map_zero]), by
    show i x⁻¹ ∈ R₀; rw [map_inv₀]; exact hu'.2.2⟩⟩
  exact h2.2 ⟨hu.1, fun h0 => hu.2.1 ((map_eq_zero_iff _ i.toRingHom.injective).1 h0), by
    have := hu.2.2; rw [Subalgebra.mem_comap, map_inv₀] at this; exact this⟩

variable {B C : LocalizedFrame k} {i : B.K →ₐ[k] C.K} {lam : C.K} {N₁' : ℕ} {F' : TorusVarietyWithBoundary k C.K C.j} {c' : PresentationChain F' F'.X}
  {sl : IdealSheaf k C.K}

theorem expansion_lam_eq_C_and_exists_presentation_below (hcube : IsCubeOneVariable B C i lam N₁') (hloc : IsLocalization C.F F' C.c c' sl) {m : PresentationFamily F'.X} (hm : m ∈ c'.M)
    {R : Subalgebra k C.K} (hR : R ∈ F'.X) {p : LocalPresentation k C.K} (hp : p ∈ m.presentationsAt R) :
    p.τ lam = MvPowerSeries.C lam ∧ ∃ pB : LocalPresentation k B.K, ∃ x ∈ B.F.X, Dominates (R.comap i) x ∧
      (∀ f ∈ x, ∀ d, coeff d (pB.τ f) ∈ x) ∧ ∃ h : p.N = pB.N,
        ∀ f d, coeff d (p.τ (i f)) = i (coeff (Finsupp.equivMapDomain (finCongr h) d) (pB.τ f)) := by
  have hB := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.subalgebraSpec_properties k
  obtain ⟨mC, hmC, hAt⟩ := forall₂_exists_mem_left_of_mem_right hloc.lifts hm
  obtain ⟨mB, hmB, hLift⟩ := forall₂_exists_mem_left_of_mem_right hcube.lifts hmC
  rw [hAt R hR] at hp
  obtain ⟨i0, rfl, R₀, hR₀, hdom⟩ := hp
  have hR₀X : R₀ ∈ C.F.X := (mC.chart i0).2.1 hR₀
  obtain ⟨pB, hpB, hInd⟩ := (hLift R₀ hR₀X).1 (mC.p i0) ⟨i0, rfl, R₀, hR₀, Desingularization.LogResolution.PBasisDegree.DominationNormalizedBlowup.dominates_refl R₀⟩
  refine ⟨hInd.2 (), pB, ?_⟩
  obtain ⟨i1, rfl, x0, hx0, hdom0⟩ := hpB
  refine ⟨x0, (mB.chart i1).2.1 hx0, Desingularization.LogResolution.PBasisDegree.DominationNormalizedBlowup.dominates_trans hdom0 (dominates_comap i hdom),
    Desingularization.LogResolution.PBasisDegree.DominationNormalizedBlowup.coeff_mem_of_mem_spec hB (mB.p i1).τ.toRingHom (mB.p i1).id0
      (fun f hf d => ((mB.chart i1).2.2.1).2.1 f hf d) hx0, ?_⟩
  obtain ⟨h, -, -, hc⟩ := hInd.1
  refine ⟨h, fun f d => ?_⟩
  obtain ⟨_, e⟩ := hc ⟨f, trivial⟩ d
  exact e

variable {e : ℕ} {δ : Fin e → Derivation ℤ k k} {D M N₁ : ℕ} {A : Subalgebra k B.K} {ϖ j : B.K}
  {O : Subalgebra k C.K} {P : LocalPresentation k C.K}

theorem ringExpChar_prime_and_charP (L : Type u) [Field L] [Algebra k L] (hp : (ringExpChar k).Prime) :
    (ringExpChar L).Prime ∧ CharP L (ringExpChar L) := by
  obtain ⟨-, hLk, -, hcL⟩ := ringExpChar_eq_and_charP_of_prime (K := L) (L := L) hp
  exact ⟨hLk ▸ hp, hLk ▸ hcL⟩

theorem presentationsCommute_torus (hp : (ringExpChar k).Prime) (hcube : IsCubeOneVariable B C i lam N₁') (hloc : IsLocalization C.F F' C.c c' sl)
    (hd : NullChartData δ D M N₁ B C i lam F' A ϖ j O P) (R : Subalgebra k C.K) : PresentationsCommute R c'.tor P := by
  obtain ⟨h1, h2⟩ := ringExpChar_prime_and_charP C.K hp
  haveI : Fact (ringExpChar C.K).Prime := ⟨h1⟩
  obtain ⟨τ, hτA, hb, hτ⟩ := hd.basis
  obtain ⟨s0', hw0, w, hw, -⟩ := exists_coord_weight_zero_and_lam_weight_one hcube hloc
  refine PresentationCommutation.presentationsCommute_of_isTorusPresentation (ringExpChar C.K) R F'.G c'.tor P c'.isTor lam hd.lam0 τ hb hτ hd.Pl
    (fun a => ?_) ⟨w, hw⟩
  obtain ⟨b, -, ⟨w', hw'⟩, e⟩ := hτA a
  obtain ⟨w'', h, -⟩ := hw0 b w' hw'
  exact ⟨w'', e ▸ h⟩

theorem presentationsCommute_of_mem_families (hp : (ringExpChar k).Prime) (hcube : IsCubeOneVariable B C i lam N₁') (hloc : IsLocalization C.F F' C.c c' sl)
    (hsub : F'.X ⊆ normalizedBlowup C.F.X sl) (hd : NullChartData δ D M N₁ B C i lam F' A ϖ j O P) {m : PresentationFamily F'.X}
    (hm : m ∈ c'.M) {R : Subalgebra k C.K} (hR : R ∈ spec O) {p : LocalPresentation k C.K} (hpR : p ∈ m.presentationsAt R) :
    PresentationsCommute R p P := by
  obtain ⟨h1, h2⟩ := ringExpChar_prime_and_charP C.K hp
  haveI : Fact (ringExpChar C.K).Prime := ⟨h1⟩
  obtain ⟨-, -, hRF, -, x, -, -, huniq, hAx, hmv, -⟩ := exists_dominated_point_of_mem_spec_nullChartData hcube hloc hsub hd hR
  obtain ⟨hlP, pB, x0, hx0X, hdom0, hkeep0, h, hcoef⟩ := expansion_lam_eq_C_and_exists_presentation_below hcube hloc hm hRF hpR
  obtain rfl : x0 = x := huniq x0 hx0X hdom0
  obtain ⟨τ, hτA, hb, hτ⟩ := hd.basis
  refine PresentationCommutation.presentationsCommute_of_fixes_of_moves_by_mul (ringExpChar C.K) R p P lam hd.lam0 τ hb hτ hd.Pl hlP (fun a d₁ d₂ hd₂ => ?_)
  obtain ⟨b, hbA, -, e⟩ := hτA a
  rw [e, hcoef]
  obtain ⟨r, hr, e2⟩ := hmv _ (hkeep0 b (hAx hbA) _) d₂
  refine ⟨r, hr, ?_⟩
  rw [map_sub, coeff_C, if_neg hd₂, sub_zero] at e2
  exact e2

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.NullChartFamily

end

section
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.NullChartFamily
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes

theorem apply_subset_of_isCoherentIdeal {k K : Type u} [Field k] [Field K] [Algebra k K] {X : BirationalSpace k K} {I : IdealSheaf k K} (hI : IsCoherentIdeal X I)
    {A : Subalgebra k K} (hA : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart A) (hAX : spec A ⊆ X) : ∀ x ∈ spec A, I x ⊆ x := by
  have hB := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.subalgebraSpec_properties k
  obtain ⟨S, -, hSA, -, hS⟩ := hI A hA hAX
  intro x hx f hf
  rw [hS x hx] at hf
  have hAx := (hB.spec_iff.1 hx).2.1
  change f ∈ Submodule.span x S at hf
  induction hf using Submodule.span_induction with
  | mem y hy => exact hAx (hSA hy)
  | zero => exact x.zero_mem
  | add a b _ _ ha hb => exact x.add_mem ha hb
  | smul r a _ ha => rw [Subalgebra.smul_def, smul_eq_mul]; exact x.mul_mem r.2 ha

variable (k : Type u) [Field k]

theorem nullFamilyOfCover_of_jacobianIdealStrictlyStable [Desingularization.LogResolution.FFiniteCharPos k] (hJ : JacobianIdealStrictlyStable k) : NullFamilyOfCover k := by
  have hp : (ringExpChar k).Prime := (Desingularization.LogResolution.ringExpChar_prime_and_charP_of_one_lt k Desingularization.LogResolution.FFiniteCharPos.pos).1
  have hNF : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizationFinite k := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.normalizationFinite_of_fFiniteCharPos k
  have hChF : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ChainProperties k := Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.chainProperties k
  intro e s δ B D M M₀ N₁ C i lam sl F' c' hpp hG hBaseFieldBound hJJ hM hN₁ hcube hsl hloc hX hJJp hcov
  have hM2 : 2 ≤ M := by omega
  have hM1 : 1 ≤ M := by omega
  have htr : Transcendental i.fieldRange lam := hcube.indep.transcendental ()
  have htop : IntermediateField.adjoin k (Set.range i ∪ {lam}) = ⊤ := by
    rw [← hcube.gen]; congr 2; ext x; simp
  have hsub : F'.X ⊆ normalizedBlowup C.F.X sl := fun R h => by rw [hX] at h; exact h.1
  obtain ⟨ι, hfin, q, l, θ, g, σv, ϖ, hch, hcover⟩ := hcov
  have hdat : ∀ t, ∃ Pt, NullChartData δ D M N₁ B C i lam F' (Algebra.adjoin k (Set.range (θ t))) (ϖ t)
      ((jacobianAt δ (θ t) (g t)).submatrix id (fun a => σv t (Sum.inl a))).det
      (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalization (nullChartSubalgebra k δ D M N₁ i (θ t)
        ((jacobianAt δ (θ t) (g t)).submatrix id (fun a => σv t (Sum.inl a))).det (ϖ t) lam)) Pt := fun t => by
    obtain ⟨hA, hAX, hθh, hϖh, hϖA, hπ, hg, hlD, hj, hJJt, hOX⟩ := hch t
    exact exists_nullChartData hp hNF s δ i lam F' (θ t) (g t) (σv t) (ϖ t) hG hM2 htr htop hA hAX hθh hϖh hϖA hπ hg hlD hj
      hJJt hOX
  choose P hd using hdat
  let Nf : PresentationFamily F'.X := ⟨ι, hfin, fun t => Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalization (nullChartSubalgebra k δ D M N₁ i (θ t)
      ((jacobianAt δ (θ t) (g t)).submatrix id (fun a => σv t (Sum.inl a))).det (ϖ t) lam), P,
    fun t => ⟨(hd t).chartO, (hd t).OX, (hd t).Palg, (hd t).Pgrp⟩, hcover, radius_eq_and_exists_isReparametrization hp hcube hloc hsub hd⟩
  have nfSt : Nf.StabilizesIdeal F'.X (pullback F'.X F'.π) := fun R hR p hpR f hf => by
    obtain ⟨t, rfl, hRt⟩ := exists_eq_presentation_of_mem_presentationsAt F'.var Nf hR hpR
    exact (hasCoeffsIn_integralClosureIdeal_and_mem_monomials hcube hloc hsub (hd t) hM1 hRt).1 f hf
  have hsinv' := Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.isStrictlyStable_pullback_jacobianIdeal_of_isLocalization hJ e s δ B D N₁ C i lam sl F' c' hG hcube hsl hloc
  let c'' : PresentationChain F' F'.X :=
  { tor := c'.tor
    isTor := c'.isTor
    M := c'.M ++ [Nf]
    πst := fun m hm => by
      rcases List.mem_append.1 hm with h | h
      · exact c'.πst m h
      · obtain rfl := List.mem_singleton.1 h; exact nfSt
    rad := fun m hm t => by
      rcases List.mem_append.1 hm with h | h
      · exact c'.rad m h t
      · obtain rfl := List.mem_singleton.1 h
        exact Or.inr fun R hR => by
          show (P t).T ∈ _
          rw [(hd t).presentation_param_eq]; exact (hasCoeffsIn_integralClosureIdeal_and_mem_monomials hcube hloc hsub (hd t) hM1 hR).2
    commT := fun m hm R hR q hq => by
      rcases List.mem_append.1 hm with h | h
      · exact c'.commT m h R hR q hq
      · obtain rfl := List.mem_singleton.1 h
        obtain ⟨t, rfl, -⟩ := exists_eq_presentation_of_mem_presentationsAt F'.var Nf hR hq
        exact presentationsCommute_torus hp hcube hloc (hd t) R
    blk := c'.blk
    blk_le := c'.blk_le.trans (by simp)
    comm := by
      rw [List.drop_append_of_le_length c'.blk_le, List.pairwise_append]
      refine ⟨c'.comm, List.pairwise_singleton _ _, fun m hm m' hm' R hR p hpR q hq => ?_⟩
      obtain rfl := List.mem_singleton.1 hm'
      obtain ⟨t, rfl, hRt⟩ := exists_eq_presentation_of_mem_presentationsAt F'.var Nf hR hq
      exact presentationsCommute_of_mem_families hp hcube hloc hsub (hd t) (List.mem_of_mem_drop hm) hRt hpR
    commB := by
      intro m hm m' hm' R hR p hpR q hq
      rw [List.take_append_of_le_length c'.blk_le] at hm
      rw [List.drop_append_of_le_length c'.blk_le] at hm'
      rcases List.mem_append.1 hm' with h | h
      · exact c'.commB m hm m' h R hR p hpR q hq
      · obtain rfl := List.mem_singleton.1 h
        obtain ⟨t, rfl, hRt⟩ := exists_eq_presentation_of_mem_presentationsAt F'.var Nf hR hq
        exact presentationsCommute_of_mem_families hp hcube hloc hsub (hd t) (List.mem_of_mem_take hm) hRt hpR
    abs := fun h R hR l' hl => c'.abs h R hR l' (by rwa [List.take_append_of_le_length c'.blk_le] at hl)
    unit := fun m hm R hR q hq hU => by
      rcases List.mem_append.1 hm with h | h
      · exact c'.unit m h R hR q hq hU
      · obtain rfl := List.mem_singleton.1 h
        obtain ⟨t, rfl, hRt⟩ := exists_eq_presentation_of_mem_presentationsAt F'.var Nf hR hq
        rw [(hd t).presentation_param_eq] at hU
        exact (isLogSubmersive_and_isRationalAt_of_isUnitIn hChF hp hcube hloc hsub (hd t) hM1 hRt hU).1
    rat := fun m hm R hR q hq hU => by
      rcases List.mem_append.1 hm with h | h
      · exact c'.rat m h R hR q hq hU
      · obtain rfl := List.mem_singleton.1 h
        obtain ⟨t, rfl, hRt⟩ := exists_eq_presentation_of_mem_presentationsAt F'.var Nf hR hq
        rw [(hd t).presentation_param_eq] at hU
        exact (isLogSubmersive_and_isRationalAt_of_isUnitIn hChF hp hcube hloc hsub (hd t) hM1 hRt hU).2 }
  refine ⟨c'', Nf, rfl, rfl, fun t => ⟨(hd t).nullP, (hd t).conv⟩, ?_, ?_, ?_, ?_⟩
  · refine ⟨Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.CodimensionBound.chainMovesConstantsByRadius c'',
      ⟨Nf, List.mem_append_right _ (List.mem_singleton_self _), fun t => ⟨(hd t).nullP, (hd t).conv⟩⟩, ?_, ?_⟩
    · intro m hm t
      rcases List.mem_append.1 hm with h | h
      · have hR : localizationAt (m.A t) ⊥ ∈ spec (m.A t) := ⟨⊥, Ideal.isPrime_bot, rfl⟩
        have hlam := (expansion_lam_eq_C_and_exists_presentation_below hcube hloc h ((m.chart t).2.1 hR)
          ⟨t, rfl, _, hR, Desingularization.LogResolution.PBasisDegree.DominationNormalizedBlowup.dominates_refl _⟩).1
        refine ⟨1, fun d => ?_, by simp, by rw [hlam, mul_one]⟩
        rw [coeff_one]; split_ifs
        · exact (m.A t).one_mem
        · exact (m.A t).zero_mem
      · obtain rfl := List.mem_singleton.1 h
        have := isUnitMultiple (hd t); exact this
    · intro R hR
      obtain ⟨t, hRt⟩ := hcover R hR
      exact (hasCoeffsIn_integralClosureIdeal_and_mem_monomials hcube hloc hsub (hd t) hM1 hRt).2
  · refine ⟨hsinv'.1, fun R hR p hMem => ?_⟩
    rcases hMem with rfl | ⟨m, hm, hpm⟩
    · exact hsinv'.2 R hR _ (Or.inl rfl)
    · rcases List.mem_append.1 hm with h | h
      · exact hsinv'.2 R hR p (Or.inr ⟨m, h, hpm⟩)
      · obtain rfl := List.mem_singleton.1 h
        obtain ⟨t, rfl, hRt⟩ := exists_eq_presentation_of_mem_presentationsAt F'.var Nf hR hpm
        exact preserves_pullback_jacobianIdeal hcube hloc hsub (hd t) hM1 hRt
  · intro I hI hIM R hR p hpR f hf
    obtain ⟨t, rfl, hRt⟩ := exists_eq_presentation_of_mem_presentationsAt F'.var Nf hR hpR
    exact hasCoeffsIn_pullback_of_powIdeal_le hcube hloc hsub (hd t) hM1 hRt I (apply_subset_of_isCoherentIdeal hI.1.1 (hd t).chartA (hd t).specA) hIM f hf
  · exact fun m h => Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.hasCodimBound_mk_of_isCubeOneVariable k B C i lam N₁ sl F' c' c'' Nf hpp hcube hsl hloc hsub rfl rfl m h

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.NullChartFamily

end
