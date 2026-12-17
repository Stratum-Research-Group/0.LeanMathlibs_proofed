import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.JacobianCriterion
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.FittingIdealPresentationIndependence
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.NullCubeLocalization
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisTheorems
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.SubalgebraSpecPropertiesHold
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ToricResolution.LogChartProperties
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.IntegralClosureCoeffs
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RankCodimension
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.LogRegularFFinite
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.TaylorCoeffJacobian
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.PolydiscInvariance
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.DeterminedNear
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.RadiusFunction
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.PowerSeriesCoeffSpan
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.SubalgebraSpecProperties
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LogCharts
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.ChartRegularityProperties
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.RestrictionToStratumClosure
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.CubeFamily
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.NormalizedBlowupVariety
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.ChartGrading
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LocalToricProperties
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisPropositions
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisComponents
import Desingularization.LogResolution.FFiniteResolution.PBasis.RegularLocalFormCoefficients
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisFractionRing
import Desingularization.LogResolution.FFiniteResolution.PBasis.SmallValuationOfResidueLift
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRange
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisLiftUniqueness
import Desingularization.LogResolution.FFiniteResolution.PBasis.PCombinations
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRangeFinrank
import Desingularization.LogResolution.FFiniteResolution.PBasis.FormallySmoothOfPBasis
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisDifferentialDeterminant
import Desingularization.LogResolution.FFiniteResolution.PBasis.RegularityCriterionOfFormallySmooth
import Desingularization.LogResolution.FFiniteResolution.PBasis.LiftModPow
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.ChartLocalization
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.IdealProductPower
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.TorificMonoid
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.LogChartRing
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.PthPowerSubfield
import Desingularization.NormalizedBlowupModels.ToricLogRegularity
import Desingularization.LogResolution.FFiniteResolution.FrobeniusFinite.FrobeniusFinite
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.SubringOfPowers
import Desingularization.LogResolution.LogChartAlgebra.LocalSubrings
import Desingularization.LogResolution.LocalPrincipalization.SncPrincipalization
import Desingularization.LogResolution.LogChartAlgebra.LogCharts
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.TaylorMapUniqueness
import Desingularization.LogResolution.LogChartAlgebra.AdjoinMonomials
import Desingularization.LogResolution.PresentationChains.BallPresentationsTorification
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasis
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.SplitMonoidChart
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.IntegerPairingSaturation
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.TaylorChartData
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFiniteEquivalences
import Desingularization.LogResolution.FunctionFieldModels.SchemeCharts
import Desingularization.LogResolution.FunctionFieldModels.FunctionFieldModels
import Desingularization.LogResolution.TorusFamilies.TorificCharts
import Desingularization.LogResolution.TorusFamilies.PowerGradedCharts
import Desingularization.LogResolution.TorusFamilies.FreeProdEquiv
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.IntegerMonomials
import Desingularization.LogResolution.LocalizedFrames.LogBlowupWallIdeals
import Desingularization.LogResolution.TorusFamilies.CharacterUnits
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.FaceComplementPrime
import Desingularization.LogResolution.ThickLocalUniformization.LocalUniformizationThick
import Desingularization.LogResolution.TorusFamilies.CharacterMonomial
import Desingularization.LogResolution.TorusFamilies.LaurentMonomialUnit
import Desingularization.LogResolution.ValuationCharts.ResidueTranscendence
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.BotSubalgebraHom
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.TorusActionDirectSum
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.TorusActionHomogeneousSubalgebra
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.MonomialSubmodules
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
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeChartRadical
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeChartConditions
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RescaleDivSeries
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.WeightGradingWalls
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.StalkSpanImages
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.LeadingMonomials
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.GaussPointCharacterization
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.DualNumberDerivations
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CoeffSeriesDerivation
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.InducedSeriesMaps
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RestrictionWords
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.HomogenizedSums
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.DimensionInduction
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeRenameCoefficients
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.Frame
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
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.PrincipalIdealPullback
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.RoundingInductionData
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.EmbeddedCube
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.LogChartData
universe u

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.JacobianIdealStability.DeterminantExpansion
open MvPowerSeries Finset

theorem det_sum_mul_eq_sum_prod_mul_det {S ι : Type*} [CommRing S] [Fintype ι] {c : ℕ} (B : Fin c → ι → S) (W : Fin c → ι → S) :
    (Matrix.of fun i l => ∑ m, B l m * W i m).det =
      ∑ ψ : Fin c → ι, (∏ l, B l (ψ l)) * (Matrix.of fun i l => W i (ψ l)).det := by
  classical
  rw [← Matrix.det_transpose]
  have h : (Matrix.of fun i l => ∑ m, B l m * W i m).transpose = fun l => ∑ m, B l m • (fun i => W i m) := by
    ext l i; simp [Matrix.transpose_apply, Finset.sum_apply, smul_eq_mul]
  rw [h]
  have := (Matrix.detRowAlternating (R := S) (n := Fin c)).toMultilinearMap.map_sum
    (fun l m => B l m • (fun i => W i m))
  simp only [AlternatingMap.coe_multilinearMap] at this
  change Matrix.detRowAlternating _ = _
  rw [this]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  rw [(Matrix.detRowAlternating (R := S) (n := Fin c)).map_smul_univ, smul_eq_mul]
  congr 1
  rw [← Matrix.det_transpose]
  rfl

theorem coeff_det_eq_sum_finsuppAntidiag {σ : Type*} [DecidableEq σ] {S : Type*} [CommRing S] {c : ℕ}
    (A : Matrix (Fin c) (Fin c) (MvPowerSeries σ S)) (d : σ →₀ ℕ) :
    coeff d A.det = ∑ e ∈ finsuppAntidiag (univ : Finset (Fin c)) d,
      (Matrix.of fun i l => coeff (e i) (A i l)).det := by
  classical
  have h2 : ∀ e : Fin c →₀ (σ →₀ ℕ), (Matrix.of fun i l => coeff (e i) (A i l)).det =
      ∑ π : Equiv.Perm (Fin c), Equiv.Perm.sign π • ∏ i, coeff (e i) (A i (π i)) := by
    intro e
    rw [← Matrix.det_transpose, Matrix.det_apply]; rfl
  simp_rw [h2]
  rw [← Matrix.det_transpose A, Matrix.det_apply, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [Units.smul_def, map_zsmul, coeff_prod, Finset.smul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Units.smul_def]
  rfl

theorem coeff_det_mem_span_det_of_mem {k K : Type u} [Field k] [Field K] [Algebra k K] (B : Subalgebra k K) {ι σ : Type} [Fintype ι]
    [DecidableEq ι] (L : Submodule B (ι → K)) {n : ℕ} (W : Fin n → ι → MvPowerSeries σ K)
    (Mm : Matrix ι ι (MvPowerSeries σ K)) (hMB : ∀ c c' γ, MvPowerSeries.coeff γ (Mm c c') ∈ B)
    (hM0 : ∀ c c', MvPowerSeries.constantCoeff (Mm c c') = if c = c' then 1 else 0)
    (hWL : ∀ r γ, (fun c' => MvPowerSeries.coeff γ (∑ c, W r c * Mm c c')) ∈ L) (C : Fin n → ι) (γ : σ →₀ ℕ) :
    MvPowerSeries.coeff γ (Matrix.of fun r j => W r (C j)).det ∈ Submodule.span B
      {x | ∃ (w : Fin n → ι → K) (C' : Fin n → ι), (∀ r, w r ∈ L) ∧ x = (Matrix.of fun r c => w r (C' c)).det} := by
  classical
  let f : MvPowerSeries σ B →+* MvPowerSeries σ K := MvPowerSeries.map B.val.toRingHom
  let M₀ : Matrix ι ι (MvPowerSeries σ B) := fun c c' γ => ⟨coeff γ (Mm c c'), hMB c c' γ⟩
  have hM : f.mapMatrix M₀ = Mm := by
    ext c c' γ; rfl
  have h0 : (constantCoeff : MvPowerSeries σ B →+* B).mapMatrix M₀ = 1 := by
    refine Matrix.ext fun c c' => Subtype.ext ?_
    have : ((((constantCoeff : MvPowerSeries σ B →+* B).mapMatrix M₀) c c' : B) : K) = constantCoeff (Mm c c') := rfl
    rw [this, hM0, Matrix.one_apply]; split_ifs <;> rfl
  have hu : IsUnit M₀.det := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, RingHom.map_det, h0, Matrix.det_one]; exact isUnit_one
  have hinv : Mm * f.mapMatrix M₀⁻¹ = 1 := by rw [← hM, ← map_mul, Matrix.mul_nonsing_inv _ hu, map_one]
  let Y : Fin n → ι → MvPowerSeries σ K := fun r c' => ∑ c, W r c * Mm c c'
  have hW : ∀ r c, W r c = ∑ m, f (M₀⁻¹ m c) * Y r m := fun r c => by
    have h1 : (Matrix.of W * Mm * f.mapMatrix M₀⁻¹) r c = W r c := by rw [Matrix.mul_assoc, hinv, Matrix.mul_one]; rfl
    rw [← h1, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun m _ => mul_comm _ _
  have e : (Matrix.of fun r j => W r (C j)) = Matrix.of fun r j => ∑ m, f (M₀⁻¹ m (C j)) * Y r m :=
    Matrix.ext fun r j => hW r (C j)
  rw [e, det_sum_mul_eq_sum_prod_mul_det (fun j m => f (M₀⁻¹ m (C j))) Y, map_sum]
  refine Submodule.sum_mem _ fun ψ _ => ?_
  rw [← map_prod, coeff_mul]
  refine Submodule.sum_mem _ fun p _ => ?_
  have : coeff p.1 (f (∏ l, M₀⁻¹ (ψ l) (C l))) * coeff p.2 (Matrix.of fun i l => Y i (ψ l)).det =
      (coeff p.1 (∏ l, M₀⁻¹ (ψ l) (C l)) : B) • coeff p.2 (Matrix.of fun i l => Y i (ψ l)).det := rfl
  rw [this, coeff_det_eq_sum_finsuppAntidiag]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun d _ =>
    Submodule.subset_span ⟨fun r c' => coeff (d r) (Y r c'), ψ, fun r => hWL r _, rfl⟩)
end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.JacobianIdealStability.DeterminantExpansion

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.JacobianIdealStability.CoherentJacobianIdeal

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.JacobianCriterion

theorem spanIn_subset_spanIn_of_le {k K : Type u} [Field k] [Field K] [Algebra k K] {A R : Subalgebra k K} (h : A ≤ R) {S T : Set K}
    (hS : S ⊆ spanIn A T) : spanIn R S ⊆ spanIn R T := by
  refine Submodule.span_le.2 fun x hx => ?_
  have hx' := hS hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul a x _ hx => exact Submodule.smul_mem (Submodule.span R T) (⟨a, h a.2⟩ : R) hx

theorem isCoherentIdeal_jacobianIdeal {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hloc : Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.NullCubeLocalization.FittingIdealIndependentOfPresentation k) {K : Type u} [Field K]
    [Algebra k K] {e : ℕ} {s : Fin e → k} {δ : Fin e → Derivation ℤ k k} {D : ℕ} (hG : IsPBasisWithDualDerivations K s δ D)
    (W : BirationalSpace k K) : IsCoherentIdeal W (jacobianIdeal δ D) := by
  intro A hA _
  have hB := subalgebraSpec_properties k
  obtain ⟨q, θ, rfl⟩ := exists_eq_adjoin_range_of_fg hA.1
  have hsub : jacobianMinors δ θ D ⊆ Algebra.adjoin k (Set.range θ) := fun x hx => by
    obtain ⟨b, rfl⟩ := exists_coe_eq_of_mem_jacobianMinors hx
    exact b.2
  obtain ⟨T, hT, hTf, hTs⟩ := hB.fin_span (hB.chart hA).1 hsub
  have htop : (⊤ : Subalgebra k K) ∈ spec (Algebra.adjoin k (Set.range θ)) := hB.top hA.2.1
  have hreg : IsRegularLocalRing (⊤ : Subalgebra k K) :=
    IsRegularLocalRing.of_ringEquiv (Subalgebra.topEquiv (R := k) (A := K)).symm.toRingEquiv
  obtain ⟨x, hx, hxu⟩ := (jacobianCriterion_of_regularIffKaehlerLocallyGenerated hB (fun p _ => Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties.regularIffKaehlerLocallyGenerated p)
    (fun p _ => Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.frobeniusFiniteOfHasPDegree p) (Desingularization.LogResolution.ringExpChar_prime_and_charP_of_one_lt k Desingularization.LogResolution.FFiniteCharPos.pos).1 K e s δ D hG q θ hA ⊤ htop).2 hreg
  refine ⟨insert x T, hTf.insert x, Set.insert_subset (hsub hx) (hT.trans hsub), ⟨x, Set.mem_insert _ _, hxu.2.1⟩,
    fun R hR => Set.Subset.antisymm ?_ ?_⟩
  · refine Submodule.span_le.2 ?_
    rintro y ⟨q', θ', hA', hR', hy⟩
    refine spanIn_subset_spanIn_of_le (hB.spec_iff.1 hR).2.1 (fun z hz => ?_) (hloc K e s δ D hG q q' θ θ' hA hA' R hR hR' hy)
    have : z ∈ spanIn (Algebra.adjoin k (Set.range θ)) T := by rw [hTs]; exact Submodule.subset_span hz
    exact Submodule.span_mono (Set.subset_insert x T) this
  · refine Submodule.span_mono ?_
    rintro y (rfl | hy)
    exacts [⟨q, θ, hA, hR, hx⟩, ⟨q, θ, hA, hR, hT hy⟩]
end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.JacobianIdealStability.CoherentJacobianIdeal

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.JacobianIdealStability.JacobianIdealPreservation

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.JacobianIdealStability.CoherentJacobianIdeal

def PreservesJacobianIdeal (k : Type u) [Field k] : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (e : ℕ) (s : Fin e → k)
  (δ : Fin e → Derivation ℤ k k) (D : ℕ), IsPBasisWithDualDerivations K s δ D → ∀ (σ : Type)
  (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K), (∀ f, MvPowerSeries.constantCoeff (τ f) = f) →
  ∀ R : Subalgebra k K, Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.Preserves τ R → Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.Preserves τ (jacobianIdeal δ D R)

variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]
theorem jacobianIdealStrictlyStable_of_preservesJacobianIdeal (hK : PreservesJacobianIdeal k) (hloc : NullCubeLocalization.FittingIdealIndependentOfPresentation k) : JacobianIdealStrictlyStable k := by
  intro K _ _ e s δ D hG j F c
  exact ⟨isCoherentIdeal_jacobianIdeal hloc hG F.X, fun R hR p hp => hK K e s δ D hG _ p.τ p.id0 R
    ((@chainProperties k _ _).mapsCoeffsInto_of_isMember c F.var F.inv hR hp).1⟩

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.JacobianIdealStability.JacobianIdealPreservation

open MvPolynomial

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.JacobianIdealStability
open Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.JacobianCriterion

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {e q : ℕ} (δ : Fin e → Derivation ℤ k k)
  (θ : Fin q → K) (B : Subalgebra k K)

noncomputable def relationSpan : Submodule B (Fin q ⊕ Fin e → K) := Submodule.span B (relationRows δ θ)

def IsQuotientRepresentation (a b : MvPolynomial (Fin q) k) (x : K) : Prop :=
  aeval θ b ≠ 0 ∧ (aeval θ b)⁻¹ ∈ B ∧ x * aeval θ b = aeval θ a

noncomputable def quotientRuleRowOf (a b : MvPolynomial (Fin q) k) (x : K) : Fin q ⊕ Fin e → K :=
  fun c => (aeval θ b)⁻¹ * (jacobianRow δ θ a c - x * jacobianRow δ θ b c)

theorem jacobianRow_mul (f g : MvPolynomial (Fin q) k) (c : Fin q ⊕ Fin e) :
    jacobianRow δ θ (f * g) c = aeval θ f * jacobianRow δ θ g c + aeval θ g * jacobianRow δ θ f c := by
  cases c <;> simp [jacobianRow, Derivation.leibniz, coeffDeriv_mul] <;> ring

theorem jacobianRow_add (f g : MvPolynomial (Fin q) k) (c : Fin q ⊕ Fin e) :
    jacobianRow δ θ (f + g) c = jacobianRow δ θ f c + jacobianRow δ θ g c := by
  rw [Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.JacobianCriterion.jacobianRow_add]; rfl

theorem jacobianRow_sub (f g : MvPolynomial (Fin q) k) (c : Fin q ⊕ Fin e) :
    jacobianRow δ θ (f - g) c = jacobianRow δ θ f c - jacobianRow δ θ g c := by
  have h := jacobianRow_add δ θ (f - g) g c
  rw [sub_add_cancel] at h
  rw [h]; ring

theorem jacobianRow_one (c : Fin q ⊕ Fin e) : jacobianRow δ θ (1 : MvPolynomial (Fin q) k) c = 0 := by
  cases c with
  | inl i => show aeval θ (pderiv i 1) = 0; simp
  | inr m => show aeval θ (coeffDeriv (δ m) 1) = 0; rw [← C_1, coeffDeriv_C]; simp

theorem jacobianRow_zero (c : Fin q ⊕ Fin e) : jacobianRow δ θ (0 : MvPolynomial (Fin q) k) c = 0 := by
  cases c <;> simp [jacobianRow, coeffDeriv]

variable {δ θ B}

theorem quotientRuleRowOf_sub_mem_relationSpan {a b a' b' : MvPolynomial (Fin q) k} {x : K} (h : IsQuotientRepresentation θ B a b x)
    (h' : IsQuotientRepresentation θ B a' b' x) : quotientRuleRowOf δ θ a b x - quotientRuleRowOf δ θ a' b' x ∈ relationSpan δ θ B := by
  obtain ⟨hb0, hbi, hx⟩ := h
  obtain ⟨hb0', hbi', hx'⟩ := h'
  have hg : aeval θ (a * b' - a' * b) = 0 := by
    simp only [map_sub, map_mul]; rw [← hx, ← hx']; ring
  have hrow : jacobianRow δ θ (a * b' - a' * b) ∈ relationRows δ θ := ⟨_, hg, rfl⟩
  have key : quotientRuleRowOf δ θ a b x - quotientRuleRowOf δ θ a' b' x =
      fun c => ((aeval θ b)⁻¹ * (aeval θ b')⁻¹) * jacobianRow δ θ (a * b' - a' * b) c := by
    funext c
    simp only [Pi.sub_apply, quotientRuleRowOf, jacobianRow_sub, jacobianRow_mul]
    rw [← hx, ← hx']
    field_simp
    ring
  rw [key]
  exact fun_mul_mem_span B (B.mul_mem hbi hbi') (Submodule.subset_span hrow)

theorem isQuotientRepresentation_add {a b a' b' : MvPolynomial (Fin q) k} {x y : K} (h : IsQuotientRepresentation θ B a b x)
    (h' : IsQuotientRepresentation θ B a' b' y) : IsQuotientRepresentation θ B (a * b' + a' * b) (b * b') (x + y) := by
  obtain ⟨hb0, hbi, hx⟩ := h
  obtain ⟨hb0', hbi', hx'⟩ := h'
  refine ⟨by rw [map_mul]; exact mul_ne_zero hb0 hb0', by rw [map_mul, mul_inv]; exact B.mul_mem hbi hbi', ?_⟩
  simp only [map_mul, map_add]; rw [← hx, ← hx']; ring

theorem isQuotientRepresentation_mul {a b a' b' : MvPolynomial (Fin q) k} {x y : K} (h : IsQuotientRepresentation θ B a b x)
    (h' : IsQuotientRepresentation θ B a' b' y) : IsQuotientRepresentation θ B (a * a') (b * b') (x * y) := by
  obtain ⟨hb0, hbi, hx⟩ := h
  obtain ⟨hb0', hbi', hx'⟩ := h'
  refine ⟨by rw [map_mul]; exact mul_ne_zero hb0 hb0', by rw [map_mul, mul_inv]; exact B.mul_mem hbi hbi', ?_⟩
  simp only [map_mul]; rw [← hx, ← hx']; ring

theorem quotientRuleRowOf_add {a b a' b' : MvPolynomial (Fin q) k} {x y : K} (h : IsQuotientRepresentation θ B a b x)
    (h' : IsQuotientRepresentation θ B a' b' y) :
    quotientRuleRowOf δ θ (a * b' + a' * b) (b * b') (x + y) = quotientRuleRowOf δ θ a b x + quotientRuleRowOf δ θ a' b' y := by
  obtain ⟨hb0, hbi, hx⟩ := h
  obtain ⟨hb0', hbi', hx'⟩ := h'
  funext c
  simp only [Pi.add_apply, quotientRuleRowOf, jacobianRow_add, jacobianRow_mul, map_mul]
  rw [← hx, ← hx']
  field_simp
  ring

theorem quotientRuleRowOf_mul {a b a' b' : MvPolynomial (Fin q) k} {x y : K} (h : IsQuotientRepresentation θ B a b x)
    (h' : IsQuotientRepresentation θ B a' b' y) :
    quotientRuleRowOf δ θ (a * a') (b * b') (x * y) = fun c => x * quotientRuleRowOf δ θ a' b' y c + y * quotientRuleRowOf δ θ a b x c := by
  obtain ⟨hb0, hbi, hx⟩ := h
  obtain ⟨hb0', hbi', hx'⟩ := h'
  funext c
  simp only [quotientRuleRowOf, jacobianRow_mul, map_mul]
  rw [← hx, ← hx']
  field_simp
  ring

variable (δ θ B)

noncomputable def quotientRuleRow (x : K) : Fin q ⊕ Fin e → K :=
  haveI := Classical.propDecidable (∃ a b, IsQuotientRepresentation θ B a b x)
  if h : ∃ a b, IsQuotientRepresentation θ B a b x then quotientRuleRowOf δ θ h.choose h.choose_spec.choose x else 0

variable {δ θ B}

theorem quotientRuleRow_sub_quotientRuleRowOf_mem {a b : MvPolynomial (Fin q) k} {x : K} (h : IsQuotientRepresentation θ B a b x) :
    quotientRuleRow δ θ B x - quotientRuleRowOf δ θ a b x ∈ relationSpan δ θ B := by
  have hex : ∃ a b, IsQuotientRepresentation θ B a b x := ⟨a, b, h⟩
  simp only [quotientRuleRow]
  rw [dif_pos hex]
  exact quotientRuleRowOf_sub_mem_relationSpan hex.choose_spec.choose_spec h

end
end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.JacobianIdealStability

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.JacobianIdealStability
open Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.JacobianCriterion

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {e q : ℕ} (δ : Fin e → Derivation ℤ k k)
  (θ : Fin q → K) (B : Subalgebra k K)

noncomputable def RelationQuotient : Type u := (Fin q ⊕ Fin e → K) ⧸ relationSpan δ θ B

noncomputable instance instAddCommGroupRelationQuotient : AddCommGroup (RelationQuotient δ θ B) := Submodule.Quotient.addCommGroup _

noncomputable instance instModuleSubtypeMemSubalgebraRelationQuotient : Module ↥B (RelationQuotient δ θ B) := Submodule.Quotient.module _

noncomputable def relationQuotientMk : (Fin q ⊕ Fin e → K) →ₗ[↥B] RelationQuotient δ θ B := (relationSpan δ θ B).mkQ

theorem relationQuotientMk_eq_zero_iff (v : Fin q ⊕ Fin e → K) : relationQuotientMk δ θ B v = 0 ↔ v ∈ relationSpan δ θ B :=
  Submodule.Quotient.mk_eq_zero _

theorem relationQuotientMk_eq_iff (v w : Fin q ⊕ Fin e → K) : relationQuotientMk δ θ B v = relationQuotientMk δ θ B w ↔ v - w ∈ relationSpan δ θ B := by
  rw [← sub_eq_zero, ← map_sub, relationQuotientMk_eq_zero_iff]

noncomputable instance instModuleMulOppositeRelationQuotient : Module (↥B)ᵐᵒᵖ (RelationQuotient δ θ B) :=
  Module.compHom _ ((RingHom.id ↥B).fromOpposite mul_comm)

instance instIsCentralScalarRelationQuotient : IsCentralScalar ↥B (RelationQuotient δ θ B) := ⟨fun _ _ => rfl⟩

variable {δ θ B}

theorem quotientRuleRow_zero_mem_relationSpan : quotientRuleRow δ θ B 0 ∈ relationSpan δ θ B := by
  have h : IsQuotientRepresentation θ B 0 1 0 := ⟨by simp, by simp [B.one_mem], by simp⟩
  have h1 := quotientRuleRow_sub_quotientRuleRowOf_mem (δ := δ) h
  have h0 : quotientRuleRowOf δ θ 0 1 0 = 0 := by funext c; simp [quotientRuleRowOf, jacobianRow_zero, jacobianRow_one]
  rwa [h0, sub_zero] at h1

theorem quotientRuleRow_add_sub_mem_relationSpan {a b a' b' : MvPolynomial (Fin q) k} {x y : K} (ha : IsQuotientRepresentation θ B a b x)
    (hb : IsQuotientRepresentation θ B a' b' y) : quotientRuleRow δ θ B (x + y) - (quotientRuleRow δ θ B x + quotientRuleRow δ θ B y) ∈ relationSpan δ θ B := by
  have e1 := quotientRuleRow_sub_quotientRuleRowOf_mem (δ := δ) (isQuotientRepresentation_add ha hb)
  rw [quotientRuleRowOf_add ha hb] at e1
  have e2 := quotientRuleRow_sub_quotientRuleRowOf_mem (δ := δ) ha
  have e3 := quotientRuleRow_sub_quotientRuleRowOf_mem (δ := δ) hb
  have : quotientRuleRow δ θ B (x + y) - (quotientRuleRow δ θ B x + quotientRuleRow δ θ B y) =
      (quotientRuleRow δ θ B (x + y) - (quotientRuleRowOf δ θ a b x + quotientRuleRowOf δ θ a' b' y)) - (quotientRuleRow δ θ B x - quotientRuleRowOf δ θ a b x) -
        (quotientRuleRow δ θ B y - quotientRuleRowOf δ θ a' b' y) := by abel
  rw [this]; exact sub_mem (sub_mem e1 e2) e3

theorem quotientRuleRow_mul_sub_mem_relationSpan {a b a' b' : MvPolynomial (Fin q) k} {x y : ↥B} (ha : IsQuotientRepresentation θ B a b x)
    (hb : IsQuotientRepresentation θ B a' b' y) :
    quotientRuleRow δ θ B ((x : K) * y) - (x • quotientRuleRow δ θ B y + y • quotientRuleRow δ θ B x) ∈ relationSpan δ θ B := by
  have e1 := quotientRuleRow_sub_quotientRuleRowOf_mem (δ := δ) (isQuotientRepresentation_mul ha hb)
  rw [quotientRuleRowOf_mul ha hb] at e1
  have e2 := (relationSpan δ θ B).smul_mem x (quotientRuleRow_sub_quotientRuleRowOf_mem (δ := δ) hb)
  have e3 := (relationSpan δ θ B).smul_mem y (quotientRuleRow_sub_quotientRuleRowOf_mem (δ := δ) ha)
  have : quotientRuleRow δ θ B ((x : K) * y) - (x • quotientRuleRow δ θ B y + y • quotientRuleRow δ θ B x) =
      (quotientRuleRow δ θ B ((x : K) * y) - fun c => (x : K) * quotientRuleRowOf δ θ a' b' y c + (y : K) * quotientRuleRowOf δ θ a b x c) -
        x • (quotientRuleRow δ θ B y - quotientRuleRowOf δ θ a' b' y) - y • (quotientRuleRow δ θ B x - quotientRuleRowOf δ θ a b x) := by
    funext c
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Subalgebra.smul_def, smul_eq_mul]
    ring
  rw [this]; exact sub_mem (sub_mem e1 e2) e3

variable (δ θ B)

noncomputable def universalDerivationAddHom (hrep : ∀ x ∈ B, ∃ a b, IsQuotientRepresentation θ B a b x) : ↥B →+ RelationQuotient δ θ B where
  toFun x := relationQuotientMk δ θ B (quotientRuleRow δ θ B x)
  map_zero' := by
    rw [ZeroMemClass.coe_zero]; exact (relationQuotientMk_eq_zero_iff δ θ B _).2 quotientRuleRow_zero_mem_relationSpan
  map_add' x y := by
    obtain ⟨a, b, ha⟩ := hrep x x.2
    obtain ⟨a', b', hb⟩ := hrep y y.2
    rw [AddMemClass.coe_add, ← map_add, relationQuotientMk_eq_iff]
    exact quotientRuleRow_add_sub_mem_relationSpan ha hb

noncomputable def universalDerivation (hrep : ∀ x ∈ B, ∃ a b, IsQuotientRepresentation θ B a b x) : Derivation ℤ ↥B (RelationQuotient δ θ B) :=
  Derivation.mk' (universalDerivationAddHom δ θ B hrep).toIntLinearMap (fun x y => by
    obtain ⟨a, b, ha⟩ := hrep x x.2
    obtain ⟨a', b', hb⟩ := hrep y y.2
    show relationQuotientMk δ θ B (quotientRuleRow δ θ B ((x * y : ↥B) : K)) =
      x • relationQuotientMk δ θ B (quotientRuleRow δ θ B y) + y • relationQuotientMk δ θ B (quotientRuleRow δ θ B x)
    rw [MulMemClass.coe_mul, ← map_smul, ← map_smul, ← map_add, relationQuotientMk_eq_iff]
    exact quotientRuleRow_mul_sub_mem_relationSpan ha hb)

theorem universalDerivation_apply (hrep : ∀ x ∈ B, ∃ a b, IsQuotientRepresentation θ B a b x) (x : ↥B) :
    universalDerivation δ θ B hrep x = relationQuotientMk δ θ B (quotientRuleRow δ θ B x) := rfl

variable {δ θ B}

theorem universalDerivation_aeval (hrep : ∀ x ∈ B, ∃ a b, IsQuotientRepresentation θ B a b x) (h : MvPolynomial (Fin q) k) (hx : aeval θ h ∈ B) :
    universalDerivation δ θ B hrep ⟨aeval θ h, hx⟩ = relationQuotientMk δ θ B (jacobianRow δ θ h) := by
  rw [universalDerivation_apply, relationQuotientMk_eq_iff]
  have hr : IsQuotientRepresentation θ B h 1 (aeval θ h) := ⟨by simp, by simp [B.one_mem], by simp⟩
  have h1 := quotientRuleRow_sub_quotientRuleRowOf_mem (δ := δ) hr
  have h0 : quotientRuleRowOf δ θ h 1 (aeval θ h) = jacobianRow δ θ h := by funext c; simp [quotientRuleRowOf, jacobianRow_one]
  rwa [h0] at h1

end
end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.JacobianIdealStability

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.JacobianIdealStability
open Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.JacobianCriterion

section
set_option synthInstance.maxHeartbeats 100000
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {e q : ℕ} (δ : Fin e → Derivation ℤ k k)
  (θ : Fin q → K) (B : Subalgebra k K) {σ : Type} (τ : K →+* MvPowerSeries σ K)
  (hk : ∀ f ∈ B, ∀ γ, MvPowerSeries.coeff γ (τ f) ∈ B)

noncomputable def restrictSeries (x : ↥B) : MvPowerSeries σ ↥B := fun γ => ⟨MvPowerSeries.coeff γ (τ x), hk x x.2 γ⟩

theorem map_val_injective : Function.Injective (MvPowerSeries.map (σ := σ) (B.val : ↥B →+* K)) := by
  intro f g h
  refine MvPowerSeries.ext (fun γ => ?_)
  have := congrArg (MvPowerSeries.coeff γ) h
  rw [MvPowerSeries.coeff_map, MvPowerSeries.coeff_map] at this
  exact Subtype.ext this

theorem map_restrictSeries (x : ↥B) : MvPowerSeries.map (B.val : ↥B →+* K) (restrictSeries B τ hk x) = τ x := by
  ext γ; rw [MvPowerSeries.coeff_map]; rfl

noncomputable def restrictRingHom : ↥B →+* MvPowerSeries σ ↥B where
  toFun := restrictSeries B τ hk
  map_one' := map_val_injective B (by rw [map_restrictSeries, map_one, OneMemClass.coe_one, map_one])
  map_mul' x y := map_val_injective B (by rw [map_mul, map_restrictSeries, map_restrictSeries, map_restrictSeries, MulMemClass.coe_mul, map_mul])
  map_zero' := map_val_injective B (by rw [map_restrictSeries, map_zero, ZeroMemClass.coe_zero, map_zero])
  map_add' x y := map_val_injective B (by rw [map_add, map_restrictSeries, map_restrictSeries, map_restrictSeries, AddMemClass.coe_add, map_add])

theorem coe_coeff_restrictRingHom (x : ↥B) (γ : σ →₀ ℕ) :
    ((MvPowerSeries.coeff γ (restrictRingHom B τ hk x) : ↥B) : K) = MvPowerSeries.coeff γ (τ x) := rfl

abbrev DifferentialsSquareZeroExt := TrivSqZeroExt ↥B (RelationQuotient δ θ B)

noncomputable instance instCommRingDifferentialsSquareZeroExt : CommRing (DifferentialsSquareZeroExt δ θ B) := TrivSqZeroExt.commRing

noncomputable def toSquareZeroSeries : ↥B →+* MvPowerSeries σ (DifferentialsSquareZeroExt δ θ B) :=
  (MvPowerSeries.map (TrivSqZeroExt.inlHom ↥B (RelationQuotient δ θ B))).comp (restrictRingHom B τ hk)

theorem coeff_toSquareZeroSeries (x : ↥B) (γ : σ →₀ ℕ) :
    MvPowerSeries.coeff γ (toSquareZeroSeries δ θ B τ hk x) = TrivSqZeroExt.inl (MvPowerSeries.coeff γ (restrictRingHom B τ hk x)) := by
  simp only [toSquareZeroSeries, RingHom.comp_apply, MvPowerSeries.coeff_map]; rfl

def SquareZeroSeries (_τ : K →+* MvPowerSeries σ K) (_hk : ∀ f ∈ B, ∀ γ, MvPowerSeries.coeff γ (_τ f) ∈ B) : Type u :=
  MvPowerSeries σ (DifferentialsSquareZeroExt δ θ B)

noncomputable instance instAddCommGroupSquareZeroSeries : AddCommGroup (SquareZeroSeries δ θ B τ hk) :=
  inferInstanceAs (AddCommGroup (MvPowerSeries σ (DifferentialsSquareZeroExt δ θ B)))

noncomputable instance instModuleSubtypeMemSubalgebraSquareZeroSeries : Module ↥B (SquareZeroSeries δ θ B τ hk) :=
  Module.compHom (MvPowerSeries σ (DifferentialsSquareZeroExt δ θ B)) (toSquareZeroSeries δ θ B τ hk)

noncomputable def toMvPowerSeries : SquareZeroSeries δ θ B τ hk →+ MvPowerSeries σ (DifferentialsSquareZeroExt δ θ B) := AddMonoidHom.id _

theorem toMvPowerSeries_smul (x : ↥B) (m : SquareZeroSeries δ θ B τ hk) :
    toMvPowerSeries δ θ B τ hk (x • m) = toSquareZeroSeries δ θ B τ hk x * toMvPowerSeries δ θ B τ hk m := rfl

variable {θ B}

noncomputable def twistedDerivationSeries (hrep : ∀ x ∈ B, ∃ a b, IsQuotientRepresentation θ B a b x) (x : ↥B) : MvPowerSeries σ (DifferentialsSquareZeroExt δ θ B) :=
  fun γ => TrivSqZeroExt.inr (universalDerivation δ θ B hrep (MvPowerSeries.coeff γ (restrictRingHom B τ hk x)))

theorem coeff_twistedDerivationSeries (hrep : ∀ x ∈ B, ∃ a b, IsQuotientRepresentation θ B a b x) (x : ↥B) (γ : σ →₀ ℕ) :
    MvPowerSeries.coeff γ (twistedDerivationSeries δ τ hk hrep x) =
      TrivSqZeroExt.inr (universalDerivation δ θ B hrep (MvPowerSeries.coeff γ (restrictRingHom B τ hk x))) := rfl

theorem twistedDerivationSeries_zero (hrep : ∀ x ∈ B, ∃ a b, IsQuotientRepresentation θ B a b x) : twistedDerivationSeries δ τ hk hrep 0 = 0 :=
  MvPowerSeries.ext fun γ => by
    rw [coeff_twistedDerivationSeries, map_zero, map_zero, map_zero, TrivSqZeroExt.inr_zero, MvPowerSeries.coeff_zero]

theorem twistedDerivationSeries_add (hrep : ∀ x ∈ B, ∃ a b, IsQuotientRepresentation θ B a b x) (x y : ↥B) :
    twistedDerivationSeries δ τ hk hrep (x + y) = twistedDerivationSeries δ τ hk hrep x + twistedDerivationSeries δ τ hk hrep y :=
  MvPowerSeries.ext fun γ => by
    rw [coeff_twistedDerivationSeries, map_add, map_add, map_add, LinearMap.map_add, coeff_twistedDerivationSeries, coeff_twistedDerivationSeries, TrivSqZeroExt.inr_add]

theorem twistedDerivationSeries_mul (hrep : ∀ x ∈ B, ∃ a b, IsQuotientRepresentation θ B a b x) (x y : ↥B) :
    twistedDerivationSeries δ τ hk hrep (x * y) = toSquareZeroSeries δ θ B τ hk x * twistedDerivationSeries δ τ hk hrep y + twistedDerivationSeries δ τ hk hrep x * toSquareZeroSeries δ θ B τ hk y :=
  MvPowerSeries.ext fun γ => by
    classical
    rw [coeff_twistedDerivationSeries, map_mul, MvPowerSeries.coeff_mul, map_sum, TrivSqZeroExt.inr_sum, map_add,
      MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun pr _ => ?_)
    rw [Derivation.leibniz, TrivSqZeroExt.inr_add, coeff_toSquareZeroSeries, coeff_toSquareZeroSeries, coeff_twistedDerivationSeries, coeff_twistedDerivationSeries,
      TrivSqZeroExt.inl_mul_inr, TrivSqZeroExt.inr_mul_inl, op_smul_eq_smul, add_comm]

noncomputable def twistedDerivation (hrep : ∀ x ∈ B, ∃ a b, IsQuotientRepresentation θ B a b x) : Derivation ℤ ↥B (SquareZeroSeries δ θ B τ hk) :=
  Derivation.mk' ({ toFun := twistedDerivationSeries δ τ hk hrep, map_zero' := twistedDerivationSeries_zero δ τ hk hrep, map_add' := twistedDerivationSeries_add δ τ hk hrep } :
      ↥B →+ SquareZeroSeries δ θ B τ hk).toIntLinearMap
    (fun x y => by
      apply (show Function.Injective (toMvPowerSeries δ θ B τ hk) from fun _ _ h => h)
      rw [map_add, toMvPowerSeries_smul, toMvPowerSeries_smul]
      show twistedDerivationSeries δ τ hk hrep (x * y) = toSquareZeroSeries δ θ B τ hk x * twistedDerivationSeries δ τ hk hrep y + toSquareZeroSeries δ θ B τ hk y * twistedDerivationSeries δ τ hk hrep x
      rw [twistedDerivationSeries_mul, mul_comm (twistedDerivationSeries δ τ hk hrep x)])

theorem toMvPowerSeries_twistedDerivation (hrep : ∀ x ∈ B, ∃ a b, IsQuotientRepresentation θ B a b x) (x : ↥B) :
    toMvPowerSeries δ θ B τ hk (twistedDerivation δ τ hk hrep x) = twistedDerivationSeries δ τ hk hrep x := rfl

end
end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.JacobianIdealStability

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.JacobianIdealStability
open Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.JacobianCriterion

section
set_option synthInstance.maxHeartbeats 100000
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {e q : ℕ} (δ : Fin e → Derivation ℤ k k)
  {θ : Fin q → K} {B : Subalgebra k K} {σ : Type} [DecidableEq σ] (τ : K →+* MvPowerSeries σ K)
  (hk : ∀ f ∈ B, ∀ γ, MvPowerSeries.coeff γ (τ f) ∈ B)

def familyInSubalgebra (hθ : ∀ i, θ i ∈ B) : Fin q → ↥B := fun i => ⟨θ i, hθ i⟩

omit [DecidableEq σ] in
theorem coe_aeval_familyInSubalgebra (hθ : ∀ i, θ i ∈ B) (g : MvPolynomial (Fin q) k) :
    ((aeval (familyInSubalgebra hθ) g : ↥B) : K) = aeval θ g := by
  show B.val (aeval (familyInSubalgebra hθ) g) = _
  rw [MvPolynomial.comp_aeval_apply]; rfl

omit [DecidableEq σ] in
theorem coe_jacobianRowInRing_familyInSubalgebra (hθ : ∀ i, θ i ∈ B) (g : MvPolynomial (Fin q) k) (c : Fin q ⊕ Fin e) :
    ((jacobianRowInRing δ (familyInSubalgebra hθ) g c : ↥B) : K) = jacobianRow δ θ g c := by
  cases c with
  | inl i => exact coe_aeval_familyInSubalgebra hθ _
  | inr m => exact coe_aeval_familyInSubalgebra hθ _

def variablesWithPBasis (hθ : ∀ i, θ i ∈ B) (s : Fin e → k) : Fin q ⊕ Fin e → ↥B
  | Sum.inl i => ⟨θ i, hθ i⟩
  | Sum.inr m => algebraMap k ↥B (s m)

omit [DecidableEq σ] in
theorem letterDifferentials_eq {M : Type u} [AddCommGroup M] [Module ↥B M] (hθ : ∀ i, θ i ∈ B) (s : Fin e → k)
    (D : Derivation ℤ ↥B M) (c : Fin q ⊕ Fin e) : letterDifferentials (familyInSubalgebra hθ) s D c = D (variablesWithPBasis hθ s c) := by
  cases c <;> rfl

omit [DecidableEq σ] in
theorem jacobianRow_X (i : Fin q) : jacobianRow δ θ (X i : MvPolynomial (Fin q) k) = Pi.single (Sum.inl i) 1 := by
  classical
  funext c
  cases c with
  | inl j =>
    show aeval θ (pderiv j (X i)) = _
    rw [pderiv_X]
    by_cases h : i = j
    · subst h; simp
    · simp [Pi.single_apply, h, Ne.symm h]
  | inr m =>
    show aeval θ (coeffDeriv (δ m) (X i)) = _
    rw [coeffDeriv_X, map_zero]; simp

omit [DecidableEq σ] in
theorem jacobianRow_C_pBasis (s : Fin e → k) (hδ : ∀ m m', δ m (s m') = if m = m' then 1 else 0) (m : Fin e) :
    jacobianRow δ θ (C (s m) : MvPolynomial (Fin q) k) = Pi.single (Sum.inr m) 1 := by
  classical
  funext c
  cases c with
  | inl j =>
    show aeval θ (pderiv j (C (s m))) = _
    rw [pderiv_C, map_zero]; simp
  | inr m' =>
    show aeval θ (coeffDeriv (δ m') (C (s m))) = _
    rw [coeffDeriv_C, aeval_C, hδ]
    by_cases h : m' = m
    · subst h; simp
    · simp [h, Pi.single_apply]

variable {δ}

noncomputable def differentialCoeffLift (hθ : ∀ i, θ i ∈ B) (s : Fin e → k) (c : Fin q ⊕ Fin e) (β : σ →₀ ℕ) :
    Fin q ⊕ Fin e → K :=
  if β = 0 then Pi.single c 1 else quotientRuleRow δ θ B (MvPowerSeries.coeff β (τ (variablesWithPBasis hθ s c)))

variable (δ) in
noncomputable def differentialMatrix (hθ : ∀ i, θ i ∈ B) (s : Fin e → k) :
    Matrix (Fin q ⊕ Fin e) (Fin q ⊕ Fin e) (MvPowerSeries σ K) :=
  fun c c' => (fun β => differentialCoeffLift (δ := δ) τ hθ s c β c' : MvPowerSeries σ K)

theorem universalDerivation_coeff_variablesWithPBasis (hrep : ∀ x ∈ B, ∃ a b, IsQuotientRepresentation θ B a b x) (hmove : ∀ f, MvPowerSeries.constantCoeff (τ f) = f)
    (hθ : ∀ i, θ i ∈ B) (s : Fin e → k) (hδ : ∀ m m', δ m (s m') = if m = m' then 1 else 0)
    (c : Fin q ⊕ Fin e) (β : σ →₀ ℕ) :
    universalDerivation δ θ B hrep (MvPowerSeries.coeff β (restrictRingHom B τ hk (variablesWithPBasis hθ s c))) = relationQuotientMk δ θ B (differentialCoeffLift (δ := δ) τ hθ s c β) := by
  by_cases hβ : β = 0
  · subst hβ
    have h0 : MvPowerSeries.coeff 0 (restrictRingHom B τ hk (variablesWithPBasis hθ s c)) = variablesWithPBasis hθ s c := by
      apply Subtype.ext
      rw [coe_coeff_restrictRingHom, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hmove]
    rw [h0, differentialCoeffLift, if_pos rfl]
    cases c with
    | inl i =>
      have hx : aeval θ (X i : MvPolynomial (Fin q) k) ∈ B := by rw [aeval_X]; exact hθ i
      have := universalDerivation_aeval (δ := δ) hrep (X i) hx
      rw [jacobianRow_X] at this
      rw [← this]; congr 1; apply Subtype.ext; simp [variablesWithPBasis]
    | inr m =>
      have hx : aeval θ (C (s m) : MvPolynomial (Fin q) k) ∈ B := by
        rw [aeval_C]; exact B.algebraMap_mem _
      have := universalDerivation_aeval (δ := δ) hrep (C (s m)) hx
      rw [jacobianRow_C_pBasis δ s hδ] at this
      rw [← this]; congr 1; apply Subtype.ext; simp [variablesWithPBasis]
  · rw [differentialCoeffLift, if_neg hβ, universalDerivation_apply, coe_coeff_restrictRingHom]

include hk in
theorem coeff_sum_mul_differentialMatrix_mem_relationSpan (hrep : ∀ x ∈ B, ∃ a b, IsQuotientRepresentation θ B a b x) (hmove : ∀ f, MvPowerSeries.constantCoeff (τ f) = f)
    (hθ : ∀ i, θ i ∈ B) (p : ℕ) (hpB : (p : K) = 0) (hpk : (p : k) = 0) (s : Fin e → k)
    (hs : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p s) (hδ : ∀ m m', δ m (s m') = if m = m' then 1 else 0)
    (g : MvPolynomial (Fin q) k) (hg : aeval θ g = 0) (γ : σ →₀ ℕ) :
    (fun c' => MvPowerSeries.coeff γ (∑ c, τ (jacobianRow δ θ g c) * differentialMatrix δ τ hθ s c c')) ∈ relationSpan δ θ B := by
  have hpB' : (p : ↥B) = 0 := Subtype.ext (by simp [hpB])
  have h := derivation_aeval_eq_sum δ p hpB' hpk s hs hδ (twistedDerivation δ τ hk hrep) (familyInSubalgebra hθ) g
  have h0 : aeval (familyInSubalgebra hθ) g = 0 := Subtype.ext (by rw [coe_aeval_familyInSubalgebra, hg]; rfl)
  rw [h0, map_zero] at h
  have h2 := congrArg (fun m => (MvPowerSeries.coeff γ (toMvPowerSeries δ θ B τ hk m)).snd) h
  simp only [map_sum, toMvPowerSeries_smul, letterDifferentials_eq, toMvPowerSeries_twistedDerivation, map_zero, TrivSqZeroExt.snd_zero, TrivSqZeroExt.snd_sum,
    MvPowerSeries.coeff_mul, coeff_toSquareZeroSeries, coeff_twistedDerivationSeries, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl,
    TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, smul_zero, add_zero, universalDerivation_coeff_variablesWithPBasis τ hk hrep hmove hθ s hδ] at h2
  have h3 : relationQuotientMk δ θ B (∑ c, ∑ pr ∈ Finset.HasAntidiagonal.antidiagonal γ,
      MvPowerSeries.coeff pr.1 (restrictRingHom B τ hk (jacobianRowInRing δ (familyInSubalgebra hθ) g c)) • differentialCoeffLift (δ := δ) τ hθ s c pr.2) = 0 := by
    rw [map_sum]
    simp only [map_sum, map_smul]
    exact h2.symm
  have h4 := (relationQuotientMk_eq_zero_iff δ θ B _).1 h3
  convert h4 using 1
  funext c'
  simp only [map_sum, Finset.sum_apply, Pi.smul_apply, Subalgebra.smul_def, smul_eq_mul,
    MvPowerSeries.coeff_mul]
  refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun pr _ => ?_))
  rw [coe_coeff_restrictRingHom, coe_jacobianRowInRing_familyInSubalgebra]
  rfl

end
end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.JacobianIdealStability

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.JacobianIdealStability
open Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.JacobianCriterion

section
set_option synthInstance.maxHeartbeats 100000
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {e q : ℕ} (δ : Fin e → Derivation ℤ k k)
  {θ : Fin q → K} {B : Subalgebra k K} {σ : Type} (τ : K →+* MvPowerSeries σ K)

theorem quotientRuleRowOf_mem {a b : MvPolynomial (Fin q) k} {x : K} (hθ : ∀ i, θ i ∈ B) (hx : x ∈ B)
    (h : IsQuotientRepresentation θ B a b x) (c : Fin q ⊕ Fin e) : quotientRuleRowOf δ θ a b x c ∈ B :=
  B.mul_mem h.2.1 (B.sub_mem (jacobianRow_mem δ B hθ a c) (B.mul_mem hx (jacobianRow_mem δ B hθ b c)))

theorem quotientRuleRow_mem (hθ : ∀ i, θ i ∈ B) {x : K} (hx : x ∈ B) (c : Fin q ⊕ Fin e) : quotientRuleRow δ θ B x c ∈ B := by
  simp only [quotientRuleRow]
  split_ifs with h
  · exact quotientRuleRowOf_mem δ hθ hx h.choose_spec.choose_spec c
  · exact B.zero_mem

theorem coeff_mem_span_minors_of_mem_minors [DecidableEq σ] (hk : ∀ f ∈ B, ∀ γ, MvPowerSeries.coeff γ (τ f) ∈ B)
    (hrep : ∀ x ∈ B, ∃ a b, IsQuotientRepresentation θ B a b x) (hmove : ∀ f, MvPowerSeries.constantCoeff (τ f) = f)
    (hθ : ∀ i, θ i ∈ B) (p : ℕ) (hpB : (p : K) = 0) (hpk : (p : k) = 0) (s : Fin e → k)
    (hs : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p s) (hδ : ∀ m m', δ m (s m') = if m = m' then 1 else 0) (n : ℕ)
    {x : K} (hx : x ∈ minors (relationRows δ θ) n) (γ : σ →₀ ℕ) :
    MvPowerSeries.coeff γ (τ x) ∈ Submodule.span B (minors (relationRows δ θ) n) := by
  classical
  obtain ⟨w, C, hw, rfl⟩ := hx
  choose g hg hgw using hw
  have e1 : τ (Matrix.of fun r c => w r (C c)).det = (Matrix.of fun r j => τ (jacobianRow δ θ (g r) (C j))).det := by
    rw [RingHom.map_det]
    congr 1
    ext r j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.of_apply, hgw]
  rw [e1]
  have hMB : ∀ c c' β, MvPowerSeries.coeff β (differentialMatrix δ τ hθ s c c') ∈ B := by
    intro c c' β
    show differentialCoeffLift (δ := δ) τ hθ s c β c' ∈ B
    simp only [differentialCoeffLift]
    split_ifs
    · by_cases h : c' = c
      · subst h; simp [B.one_mem]
      · simp [Pi.single_apply, h, B.zero_mem]
    · exact quotientRuleRow_mem δ hθ (hk _ (variablesWithPBasis hθ s c).2 β) c'
  have hM0 : ∀ c c', MvPowerSeries.constantCoeff (differentialMatrix δ τ hθ s c c') = if c = c' then 1 else 0 := by
    intro c c'
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    show differentialCoeffLift (δ := δ) τ hθ s c 0 c' = _
    simp only [differentialCoeffLift, if_pos rfl, Pi.single_apply]
    by_cases h : c = c'
    · subst h; simp
    · simp [h, Ne.symm h]
  have hWL : ∀ r β, (fun c' => MvPowerSeries.coeff β (∑ c, τ (jacobianRow δ θ (g r) c) * differentialMatrix δ τ hθ s c c')) ∈ relationSpan δ θ B :=
    fun r β => coeff_sum_mul_differentialMatrix_mem_relationSpan (δ := δ) τ hk hrep hmove hθ p hpB hpk s hs hδ (g r) (hg r) β
  have hdet := Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.JacobianIdealStability.DeterminantExpansion.coeff_det_mem_span_det_of_mem B (relationSpan δ θ B) (fun r c => τ (jacobianRow δ θ (g r) c)) (differentialMatrix δ τ hθ s)
    hMB hM0 hWL C γ
  refine (Submodule.span_le.2 ?_) hdet
  have hsub : ((relationSpan δ θ B : Set (Fin q ⊕ Fin e → K))) ⊆ Submodule.span B (relationRows δ θ) := fun v hv => hv
  exact minors_subset_span_minors_of_subset_span B hsub n

end
end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.JacobianIdealStability

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.JacobianIdealStability
open Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.JacobianCriterion

section
set_option synthInstance.maxHeartbeats 100000

theorem jacobianMinors_subset_minors {k K : Type u} [Field k] [Field K] [Algebra k K] {e : ℕ} (δ : Fin e → Derivation ℤ k k)
    {q : ℕ} (θ : Fin q → K) (D : ℕ) : jacobianMinors δ θ D ⊆ minors (relationRows δ θ) (q + e - D) := by
  rintro x ⟨g, C, hg, -, rfl⟩
  refine ⟨fun r => jacobianRow δ θ (g r), C, fun r => ⟨g r, hg r, rfl⟩, ?_⟩
  congr 1
  ext a b
  exact jacobianAt_apply δ θ g a (C b)

theorem preserves_jacobianIdeal_of_preserves {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] {K : Type u} [Field K] [Algebra k K] {e : ℕ}
    {s : Fin e → k} {δ : Fin e → Derivation ℤ k k} {D : ℕ} (hG : IsPBasisWithDualDerivations K s δ D) {σ : Type}
    (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) (hmove : ∀ f, MvPowerSeries.constantCoeff (τ f) = f)
    (R : Subalgebra k K) (hkeep : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.Preserves τ R) : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.Preserves τ (jacobianIdeal δ D R) := by
  classical
  obtain ⟨hpr, hchar⟩ := Desingularization.LogResolution.ringExpChar_prime_and_charP_of_one_lt k Desingularization.LogResolution.FFiniteCharPos.pos
  set p := ringExpChar k with hpdef
  have hpk : (p : k) = 0 := CharP.cast_eq_zero k p
  have hpK : (p : K) = 0 := by rw [← map_natCast (algebraMap k K), hpk, map_zero]
  have hs : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p s := hG.basis
  have hδ := hG.deriv
  let τr : K →+* MvPowerSeries σ K := τ.toRingHom
  have hk : ∀ f ∈ R, ∀ γ, MvPowerSeries.coeff γ (τr f) ∈ R := fun f hf γ => hkeep f hf γ
  intro f hf
  unfold jacobianIdeal spanIn at hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨q, θ, hch, hR, hxθ⟩ := hx
    have hloc := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IntegralClosureCoefficients.isLocalizationOf_of_mem_spec hR
    have hθ : ∀ i, θ i ∈ R := fun i => hloc.1 (Algebra.subset_adjoin ⟨i, rfl⟩)
    have hpoly : ∀ y ∈ Algebra.adjoin k (Set.range θ), ∃ P : MvPolynomial (Fin q) k, aeval θ P = y := by
      intro y hy
      rw [Algebra.adjoin_range_eq_range_aeval] at hy
      exact (AlgHom.mem_range _).1 hy
    have hrep : ∀ y ∈ R, ∃ a b, IsQuotientRepresentation θ R a b y := by
      intro y hy
      obtain ⟨a, ha, b, hb, hbU, rfl⟩ := hloc.2 y hy
      obtain ⟨P, rfl⟩ := hpoly a ha
      obtain ⟨Q, rfl⟩ := hpoly b hb
      exact ⟨P, Q, hbU.2.1, hbU.2.2, by field_simp [hbU.2.1]⟩
    intro γ
    have h1 := coeff_mem_span_minors_of_mem_minors δ τr hk hrep hmove hθ p hpK hpk s hs hδ (q + e - D)
      (jacobianMinors_subset_minors δ θ D hxθ) γ
    have h2 : Submodule.span R (minors (relationRows δ θ) (q + e - D)) = Submodule.span R (jacobianMinors δ θ D) := by
      rw [span_jacobianMinors δ θ D R]; unfold fittingIdeal; rw [Fintype.card_fin]
    rw [h2] at h1
    refine (Submodule.span_mono ?_) h1
    intro z hz
    exact ⟨q, θ, hch, hR, hz⟩
  | zero => intro γ; rw [map_zero, map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => intro γ; rw [map_add, map_add]; exact Submodule.add_mem _ (hx γ) (hy γ)
  | smul b x _ hx =>
    intro γ
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul, MvPowerSeries.coeff_mul]
    refine Submodule.sum_mem _ (fun pr _ => ?_)
    exact mul_mem_span_of_mem_subalgebra R (hkeep _ b.2 pr.1) (hx pr.2)

theorem preservesJacobianIdeal {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] : Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.JacobianIdealStability.JacobianIdealPreservation.PreservesJacobianIdeal k :=
  fun _ _ _ _ _ _ _ hG _ τ hmove R hkeep => preserves_jacobianIdeal_of_preserves hG τ hmove R hkeep

theorem jacobianIdealStrictlyStable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] : JacobianIdealStrictlyStable k :=
  Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.JacobianIdealStability.JacobianIdealPreservation.jacobianIdealStrictlyStable_of_preservesJacobianIdeal preservesJacobianIdeal (Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.FittingIdealLocalization.fittingIdealIndependentOfPresentation k)

end
end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.JacobianIdealStability
