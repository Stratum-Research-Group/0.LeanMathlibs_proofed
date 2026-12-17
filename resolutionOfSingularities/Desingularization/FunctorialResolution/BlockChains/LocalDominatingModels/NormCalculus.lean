import Desingularization.SemistableReduction.LocalDominatingModels.NormCalculus
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.BallFamilies
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.Cubes
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

structure _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs : Prop where
  resolutionHypotheses_of_logRegularChartProperties : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.Hypotheses k
  base : BirationalAlgebra.SubalgebraSpectrumProperties k
  grad : BirationalAlgebra.GradingProperties k
  var : BirationalAlgebra.NormalVarietyProperties k
  idls : BirationalAlgebra.CoherentIdealProperties k
  icl : BirationalAlgebra.IntegralClosureProperties k
  iclInv : BirationalAlgebra.IntegralClosureInvariant k
  valTest : BirationalAlgebra.ValuativeCriterion k
  normalizedBlowupChartDescription : BirationalAlgebra.NormalizedBlowupChartDescription k
  nbl2 : BirationalAlgebra.NormalizedBlowupProperties k
  closeGen : BirationalAlgebra.ClosureExtensionProperties k
  valuation_point : BirationalAlgebra.SeminormPointProperties k
  model : BirationalAlgebra.NormalizedBlowupModelProperties k
  krull : BirationalAlgebra.KrullProperty k
  tubeTopology : BirationalAlgebra.TubeTopology k
  trdegResidueEqEffPlusRank : TrdegResidueEqEffPlusRank k
  goodChart : BirationalAlgebra.LogCharts.ExistsLogChartNearPoint k
  chartGood : BirationalAlgebra.LogCharts.LogChartPointHasLogCoord k
  chartSat : BirationalAlgebra.LogCharts.LogChartSaturatedExtension k
  chartTaylor : BirationalAlgebra.LogCharts.LogChartTaylorExistsUnique k
  monoForm : BirationalAlgebra.LogCharts.MonomialDivisorUnitTimesMonomial k
  monoUnit : BirationalAlgebra.LogCharts.TaylorPreservesMonomialDivisor k
  monomialsMemMono : BirationalAlgebra.LogCharts.MonoidMonomialsAreMonomial k
  torusAut : BirationalAlgebra.LogCharts.TorusActsByAutomorphisms k
  reparam : BirationalAlgebra.LogCharts.ReparametrizationGaussNorm k
  taylorPt : BirationalAlgebra.LogCharts.ExistsUniqueTaylorMapAtPoint k
  sepBasis : BirationalAlgebra.LogCharts.LogCoordSeparatingTranscendenceBasis k
  mLocal : BirationalAlgebra.LogCharts.TaylorStableIdealMonomial k
  codimLEBlowupAndUnitIdeal : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.CodimLEBlowupAndUnitIdeal k

structure _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties : Prop where
  cubeEx : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsCube k
  cubeProperties : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeProperties k
  cubeGood : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubePreservesGood k
  torMono : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.TorusWeightIsMonomial k
  torify : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsWallTorification k
  quot : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsWallQuotient k
  locEx : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsLocalization k
  localizationProperties : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizationProperties k
  cod0 : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.DetectsOfCodimZero k
  ballEx : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsBallFamilyExtension k
  ballCod : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.BallFamilyCodimLE k
  ballDn : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.BallFamilyHasseNormLE k

structure _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IdealDominationProperties : Prop where
  step : ∀ (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) s J, A.IsStable s → A.IsStable J → ∃ s', A.IsStable s' ∧ IsLogRefinement A.F s s' ∧
    ∀ w ∈ A.F.tube A.space, A.ModelBoundsTaylorNorm s J w → IsPrincipalAtCenterOnBlowup A.F s' J w
  characterDegree : ∀ (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (n : ℕ) s₀ (s : Fin n → Desingularization.LogRegularModels.IdealSheaf k A.K), A.IsStable s₀ → (∀ l, A.IsStable (s l)) →
    ∃ (s₀' : Desingularization.LogRegularModels.IdealSheaf k A.K) (s' : Fin n → Desingularization.LogRegularModels.IdealSheaf k A.K), A.IsStable s₀' ∧ IsLogRefinement A.F s₀ s₀' ∧ ∀ l, A.IsStable (s' l) ∧ IsLogRefinement A.F (s l) (s' l) ∧
      ∀ w ∈ A.F.tube A.space, A.BoundsMutually (s l) s₀ w → ∃ R, IsCenterOnNormalizedBlowup A.F (s' l) w R ∧ IsCenterOnNormalizedBlowup A.F s₀' w R
  trans : ∀ (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) t s J, A.IsStable t → A.IsStable s → A.IsStable J → ∀ w ∈ A.F.tube A.space, A.ModelBoundsTaylorNorm t s w → A.ModelBoundsTaylorNorm s J w → A.ModelBoundsTaylorNorm t J w
  eqv : ∀ (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) s s' J, A.IsStable s → A.IsStable s' → A.F.IsAdmissibleIdeal A.space J → ∀ w ∈ A.F.tube A.space, A.BoundsMutually s s' w →
    (∀ n, maxDerivNorm A.F s' J n w = maxDerivNorm A.F s J n w) ∧ ∀ r, 0 ≤ r → r ≤ 1 → ballSup A.F s' J r w = ballSup A.F s J r w
  ops : ∀ (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) s a b, A.F.IsAdmissibleIdeal A.space s → A.F.IsAdmissibleIdeal A.space a → A.F.IsAdmissibleIdeal A.space b → ∀ w ∈ A.F.tube A.space,
    (A.ModelBoundsTaylorNorm s (mulIdeal a b) w ↔ A.ModelBoundsTaylorNorm s a w ∧ A.ModelBoundsTaylorNorm s b w) ∧ (A.ModelBoundsTaylorNorm s a w → A.ModelBoundsTaylorNorm s b w → A.ModelBoundsTaylorNorm s (addIdeal a b) w) ∧
    (∀ n, 0 < n → (A.ModelBoundsTaylorNorm s (powIdeal a n) w ↔ A.ModelBoundsTaylorNorm s a w)) ∧ (A.ModelBoundsTaylorNorm s A.unitIdeal w ↔ IsLogRegularAtCenterOnBlowup A.F s w) ∧ (A.ModelBoundsTaylorNorm s a w → IsLogRegularAtCenterOnBlowup A.F s w) ∧
    (IsLogRegularAtCenterOnBlowup A.F s w → A.ModelBoundsTaylorNorm s s w ∧ A.ModelBoundsTaylorNorm s A.F.π w)
  gauss : ∀ (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) s, A.F.IsAdmissibleIdeal A.space s → ∀ w ∈ A.F.link, IsLogRegularAtCenterOnBlowup A.F s w → ∃ η ∈ A.F.link, ∀ J, A.F.IsAdmissibleIdeal A.space J →
    (A.ModelBoundsTaylorNorm s J w ↔ A.idealNorm J η = A.idealNorm J w)
  st : ∀ (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k), A.IsStable A.unitIdeal ∧ A.IsStable A.F.π ∧ ∀ a b, A.IsStable a → A.IsStable b → A.IsStable (mulIdeal a b) ∧ A.IsStable (addIdeal a b) ∧
    ∀ n, A.IsStable (powIdeal a n)
  up : ∀ (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ), _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N →
    ∀ s J, A.F.IsAdmissibleIdeal A.space s → A.F.IsAdmissibleIdeal A.space J → ∀ u ∈ B.F.tube B.space, ∀ w, IsRestriction i u w → IsLogRegularAtCenterOnBlowup A.F s w →
    (B.ModelBoundsTaylorNorm (pullAlong i A.space s) (pullAlong i A.space J) u ↔ A.ModelBoundsTaylorNorm s J w)

structure _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus : Prop where
  taylorExpansion : TaylorMapComputesDerivNormAndBallSup k
  num : TaylorNormNumericalProperties k
  bound : LogOrderBoundedOnGoodLocus k
  ballPt : GaussPointOfBallExists k
  lb : LocalLogBlowupProperties k
  cn : CenterPrincipalityOpennessProperties k
  see : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IdealDominationProperties k
end Desingularization.SemistableReduction.Cubes
