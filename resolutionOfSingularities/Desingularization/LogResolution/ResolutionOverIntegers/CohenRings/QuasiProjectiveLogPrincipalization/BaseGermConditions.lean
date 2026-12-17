import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LevelSpace
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.PrincipalBoundaryGerm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.CubeTowerGerm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.DominantNormalResolution
import Desingularization.LogResolution.ResolutionOverIntegers.FamilyExtensions.JoinAtBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.InvertibleBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.EquivariantMoves
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.WittVectorDVR.ResidueFieldCardinality
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.ClosedSubvarietyEmbedding
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.RadiusFunction
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.PowerSeriesCoeffSpan
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.SubalgebraSpecProperties
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LogCharts
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.ChartRegularityProperties
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.RestrictionToStratumClosure
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.LocalResolutionHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableBlowupWindow
import Desingularization.CubePatching.UniformizationGerms
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormSphereGermDefs
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RationalPowerIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LogPrincipalizationDefs
import Desingularization.CubePatching.ClosedUnderOperations
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.Patching Desingularization.Patching Desingularization.LogResolution.ExistenceOfResolution.FamilyPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
universe u

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.HasLeaflessFamilyExtension (G : Desingularization.Patching.UniformizationData) (i : ℕ) : Prop :=
  ∀ (K₀ : Set (G.L i)) (ψ : G.QFunction i) (a' a : ℝ) (I : G.LogFunctionIndex i) (s₀ : G.Str i),
    Desingularization.Patching.UniformizationData.IsSaturated K₀ → a' < a → K₀ ⊆ Desingularization.Patching.UniformizationData.principalLocusQFunction s₀ ψ → ∃ t₀ : G.Str i, Desingularization.Patching.UniformizationData.IsPrincipalizationOf s₀ K₀ I t₀

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsQuasiProjectivePrincipalBoundary {K : Type u} [Field K] [Algebra Λ K] (F : InvertibleBoundaryVariety Λ K 0 p t) : Prop :=
  IsQuasiProjective F.X ∧ ∀ R ∈ F.X, IsPrincipalAt F.π R

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.NormSphereGermGlues : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (F : InvertibleBoundaryVariety Λ K 0 p t) (h : NormSphereGermAxioms F.toEquivariantBoundaryVariety) (hP : ValuativePointProperties Λ)
    (hM : ModelProperties Λ), IsQuasiProjectivePrincipalBoundary Λ p t F → (germOfNormSphere F.toEquivariantBoundaryVariety h hP hM).CanGlue

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.NormSphereGermHasJoinAtBase : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (F : InvertibleBoundaryVariety Λ K 0 p t) (h : NormSphereGermAxioms F.toEquivariantBoundaryVariety) (hP : ValuativePointProperties Λ)
    (hM : ModelProperties Λ), IsQuasiProjectivePrincipalBoundary Λ p t F → HasJoinAtBase (germOfNormSphere F.toEquivariantBoundaryVariety h hP hM)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.NormSphereGermHasLeaflessFamilyExtension : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (F : InvertibleBoundaryVariety Λ K 0 p t) (h : NormSphereGermAxioms F.toEquivariantBoundaryVariety) (hP : ValuativePointProperties Λ)
    (hM : ModelProperties Λ), IsQuasiProjectivePrincipalBoundary Λ p t F → HasLeaflessFamilyExtension (germOfNormSphere F.toEquivariantBoundaryVariety h hP hM) 0

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.SncPrincipalizingModelsExist : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (F : InvertibleBoundaryVariety Λ K 0 p t), IsQuasiProjectivePrincipalBoundary Λ p t F →
    ExistsSncPrincipalizingModel F.toEquivariantBoundaryVariety

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LogPrincipalizationOfPrincipalBoundary : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (F : InvertibleBoundaryVariety Λ K 0 p t), IsQuasiProjective F.X →
    (∀ R ∈ F.X, IsPrincipalAt F.π R) → HasStructureNearEveryPoint F.toEquivariantBoundaryVariety → ∀ (l : ℕ) (I : Fin l → IdealSheaf Λ K), IdealsCosupportedInBoundary F.toEquivariantBoundaryVariety I →
      LogPrincipalizationNearBoundary F.toEquivariantBoundaryVariety I

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ReducesToPrincipalBoundary : Prop := LogPrincipalizationOfPrincipalBoundary Λ p κ red s t φ → LogPrincipalizationNearBoundaryOfStructures Λ p κ red s t φ
end

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsAdmissibleBase {K : Type u} [Field K] [Algebra Λ K] (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase Λ K) : Prop :=
  B.F.p = p ∧ BoundaryContainsParameters B.F t ∧ IsQuasiProjective B.F.X

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsGoodPerfectValuation {K : Type u} [Field K] [Algebra Λ K] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase Λ K) : Prop :=
  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V ∧ BoundedSeminormsArePullbacks V κ ∧ Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V ∧
    Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.ChartLifts.IsLargeResidueField Λ V ∧
    ∀ (l : ℕ) (K' : Type u) [Field K'] [Algebra Λ K'] [Algebra K K'] [IsScalarTower Λ K K']
      (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase B.F l K'), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.TubeCoveredByUntiltPoints V t X'.F

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermGlues : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (O : Type u) [CommRing O] [CharP O p]
    [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase Λ K)
    (T : CubeTower B.F) (h : BaseGermAxioms V t B T), IsGoodPerfectValuation Λ p κ t V B → IsAdmissibleBase Λ p t B → (cubeTowerGerm h).CanGlue

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermSlices : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (O : Type u) [CommRing O] [CharP O p]
    [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase Λ K)
    (T : CubeTower B.F) (h : BaseGermAxioms V t B T), IsGoodPerfectValuation Λ p κ t V B → IsAdmissibleBase Λ p t B → (cubeTowerGerm h).SliceExtension

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermHasFamilyExtension : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (O : Type u) [CommRing O] [CharP O p]
    [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase Λ K)
    (T : CubeTower B.F) (h : BaseGermAxioms V t B T), IsGoodPerfectValuation Λ p κ t V B → IsAdmissibleBase Λ p t B → ∀ i, HasFamilyExtension (cubeTowerGerm h) i

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermFills : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (O : Type u) [CommRing O] [CharP O p]
    [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase Λ K)
    (T : CubeTower B.F) (h : BaseGermAxioms V t B T), IsGoodPerfectValuation Λ p κ t V B → IsAdmissibleBase Λ p t B →
      ∀ i k', i + 1 ≤ k' → (cubeTowerGerm h).FillsCube i k'

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermEventuallyEmpty : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (O : Type u) [CommRing O] [CharP O p]
    [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase Λ K)
    (T : CubeTower B.F) (h : BaseGermAxioms V t B T), IsAdmissibleBase Λ p t B → ∃ D, (cubeTowerGerm h).WallsEmptyAboveDim D

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermJoinsAtLevelZero : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (O : Type u) [CommRing O] [CharP O p]
    [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase Λ K)
    (T : CubeTower B.F) (h : BaseGermAxioms V t B T), IsGoodPerfectValuation Λ p κ t V B → IsAdmissibleBase Λ p t B → (cubeTowerGerm h).CanJoin 0 0

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermConditions : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (O : Type u) [CommRing O] [CharP O p]
    [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase Λ K)
    (T : CubeTower B.F), IsGoodPerfectValuation Λ p κ t V B → IsAdmissibleBase Λ p t B → BaseGermAxioms V t B T
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
