import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.HomogeneousCoverDictionaryInput
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.MonomialBaseRigidity
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltFieldIsValued)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb]

def NaturalCoverAndMonoRigidCover : Prop :=
  ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [FaithfulSMul Λ K₀] [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV]
    [Algebra K₀ KV] [IsScalarTower Λ K₀ KV] {l : ℕ} (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t) (N : ℕ) (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV) (V : PointSpace Λ KV),
    1 ≤ N → F₀.p = p → Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsBase F₀.toEquivariantBoundaryVariety (some N) → ExistsWittBase p red t → MonicPolynomialsHaveRoots Vp → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundedSeminormsArePullbacks Vp kb →
    StandingHypotheses p F₀ X' V Vp N → NaturalChartsCoverBoundaryWithWeightZero p F₀ N X' V ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.IsRigidOnNaturalChartsOfMonomialBase p F₀ N X' V Vp

def ExistsGoodLinkedChartFamilyOfMonoRigid : Prop :=
  ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [FaithfulSMul Λ K₀] [Field KV] [Algebra Λ KV]
    [FaithfulSMul Λ KV] [Algebra K₀ KV] [IsScalarTower Λ K₀ KV] {l : ℕ} (FV : EquivariantBoundaryVariety Λ KV l)
    (TD : TiltProductData Vp Λ kb red KV t l FV) (ek : IsSurjectiveReductionWithKernel p red t) (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t) (N : ℕ)
    (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV) (V : PointSpace Λ KV), BoundaryComponentsPrime TD → HasHomogeneousChartPairs TD → ExistsWittBase p red t → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters FV t →
    FV.X = V → FV.G = X'.F.G → FV.π = pullback X'.F.X X'.F.π → FV.p = p → 1 ≤ N → MonicPolynomialsHaveRoots Vp → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundedSeminormsArePullbacks Vp kb →
    StandingHypotheses p F₀ X' V Vp N →
    (∃ R ∈ V, (1 : KV) ∉ pullback X'.F.X X'.F.π R) → NaturalChartsCoverBoundaryWithWeightZero p F₀ N X' V → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.IsRigidOnNaturalChartsOfMonomialBase p F₀ N X' V Vp →
    ∃ (m : ℕ) (L : Fin m → LinkedChart TD ek F₀ N X' V), IsAdmissibleLinkedFamily L
end

def DictionaryInputWithBaseOfMonoRigidCover (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsNoetherianRing Λ] [IsLocalRing Λ]
    [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] : Prop :=
  (∀ (red : Λ →+* kb) {e mt : ℕ} (s : Fin e → Λ) (t : Fin mt → Λ) (φ : Λ →+* Λ)
    (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p kb red s t φ), ExistsTiltWithProductStructure Vp Λ hB) → FrameOfHomogeneousOpen Λ → OpenModelHasQuasiProjectiveSections Λ →
  ExistsTiltProductDataPrimeHomogeneous Vp Λ kb → NaturalCoverAndMonoRigidCover Vp Λ kb → ExistsGoodLinkedChartFamilyOfMonoRigid Vp Λ kb → BaseChartMeetsBoundary Vp Λ →
  ExistsLocalBaseTransition Λ → BaseMovesCloseUnique Λ → BaseMovesCloseSymmTrans Λ → IsBaseTransitionMatrixOne Λ → ExistsCloseLiftOfSimilarMoves Λ → IdentityPrincipleOnDVRLikePoints.{u, u} Vp kb → LiesUnderOfAgree Vp Λ kb → ExistsTransitionMatrices Vp Λ kb →
  ProductAtlasExistsOfBaseMeetsBoundary Vp Λ kb → AllComponentEquationsCompatible Vp Λ kb → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.ExistsLiesUnder Vp Λ kb → BasisConditionOfLiesUnder Vp Λ kb → GluingConditionOfBasis Vp Λ kb → SourceCompatibleOfComponentEquations Vp Λ kb → TargetCompatibleOfComponentEquations Vp Λ kb →
  ExistsOverlapLocalization.{u} p → CompatibleCompRingHom.{u} p → PowerSeriesMapExtendsToLocalization.{u} → ExistsTranslatedCoordinateAtlas Vp Λ kb → ChartExponentEqTiltExponentOfVanishing Vp Λ kb →
  LiesOverIffHasCompatibleReduction Vp Λ kb → ExistsPointOverOnChart Vp Λ kb → ExistsCentredLiftInCharts Vp Λ kb → ExistsIntegralChart Vp kb → ExistsOpenMovePointOnLinkedChart Vp Λ kb →
  OpenMoveCharacterizationOnLinkedChartProductData Vp Λ kb → ExistsDictionaryInputWithBase Vp Λ kb

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
