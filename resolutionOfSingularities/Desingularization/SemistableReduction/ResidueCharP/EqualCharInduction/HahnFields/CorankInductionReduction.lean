import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.StableChartHahnComponents
import Desingularization.SemistableReduction.ResidueCharP.EqualCharAmbientFields.CharPOpenGround
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.HahnFields.StandingHypotheses
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.HahnInductionDefs
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.GaussStartFamilyDefs
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.TowerWithBound
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.BackwardStabilityDefs
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.PushedEmbeddingDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.StabilizingGaussExtensions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.RadiusShifts.LargeCompleteAmbientField
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.RadiusShifts.EquivariantTranslationDefs
noncomputable section
open IntermediateField
open scoped NNReal
universe u

namespace Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily.HahnFieldInduction
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InductionOnCorank
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationInduction

def ForallHahnField (P : ∀ (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω], Prop) : Prop :=
  Desingularization.SemistableReduction.EqualCharHahnFields.ForallStandingHypotheses.{u} fun _ _ gr _ κ _ _ _ _ => P gr.Eb (AbsorbingWords.RealHahnSeriesField κ)

def OutputOfAdjoiningElementOfSameCorank : Prop := ExistsGaussStartFamily.{u} → Desingularization.SemistableReduction.EqualCharHahnFields.ForallStandingHypotheses.{u} fun _ _ gr _ κ _ _ _ _ =>
  FamiliesExtendToGaussExtensions gr.Eb (AbsorbingWords.RealHahnSeriesField κ) → FlowExtendsToGaussExtension gr.Eb (AbsorbingWords.RealHahnSeriesField κ) → FormalFlowRadiusProperties gr.Eb (AbsorbingWords.RealHahnSeriesField κ) → TorusInvariantValuationIsGauss gr.Eb (AbsorbingWords.RealHahnSeriesField κ) →
  StableAtOfTorusComposite gr.Eb (AbsorbingWords.RealHahnSeriesField κ) →
  ∀ (p : ℕ) [Fact p.Prime] [CharP gr.Eb p] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField gr.Eb] [CompleteSpace (AbsorbingWords.RealHahnSeriesField κ)] [IsAlgClosed (AbsorbingWords.RealHahnSeriesField κ)],
  IsLargeExtension gr.Eb (AbsorbingWords.RealHahnSeriesField κ) →
  ∀ (K₀ : IntermediateField gr.Eb (AbsorbingWords.RealHahnSeriesField κ)) (j : ℕ) (T : Fin j → AbsorbingWords.RealHahnSeriesField κ) (N : ℕ) (a : Fin N → AbsorbingWords.RealHahnSeriesField κ) (n : ℕ)
    (St : FlowConfiguration K₀ j T N a n), StabilizingGaussExtensionCorankSucc.InductionDatumHypotheses K₀ T a → 0 < corank (adjoinParams K₀ T) →
  ∀ (M : IntermediateField gr.Eb (AbsorbingWords.RealHahnSeriesField κ)) (g : ℝ≥0) (A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing gr.Eb (normValuation (AbsorbingWords.RealHahnSeriesField κ))) (AbsorbingWords.RealHahnSeriesField κ))
    (Ψ : Finset (AbsorbingWords.RealHahnSeriesField κ)), StabilizingGaussExtensionCorankSucc.InductionCallHypotheses K₀ T a M g A Ψ →
    ∃ (u₀ : AbsorbingWords.RealHahnSeriesField κ) (St' : FlowConfiguration K₀ (j + 1) (Fin.append T ![u₀]) N a (n + 2)) (t₀ : Fin (n + 2)) (j₀ : Fin N),
      Nonempty (AbsorbingWords.StartingFamilyData (St'.family t₀) j₀) ∧ StabilizingGaussExtensionCorankSucc.InductionDatumHypotheses K₀ (Fin.append T ![u₀]) a ∧
      corank (adjoinParams K₀ (Fin.append T ![u₀])) = corank (adjoinParams K₀ T) ∧
      ∃ (M' : IntermediateField gr.Eb (AbsorbingWords.RealHahnSeriesField κ)) (A' : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing gr.Eb (normValuation (AbsorbingWords.RealHahnSeriesField κ))) (AbsorbingWords.RealHahnSeriesField κ))
        (Ψ' : Finset (AbsorbingWords.RealHahnSeriesField κ)), StabilizingGaussExtensionCorankSucc.InductionCallHypotheses K₀ (Fin.append T ![u₀]) a M' g A' Ψ' ∧
        (HasStabilizingGaussExtension gr.Eb (AbsorbingWords.RealHahnSeriesField κ) K₀ (j + 1) (Fin.append T ![u₀]) N a (n + 2) St' M' g A' Ψ' →
          HasStabilizingGaussExtension gr.Eb (AbsorbingWords.RealHahnSeriesField κ) K₀ j T N a n St M g A Ψ)

def OutputOfPushedValuationAndCorankInduction : Prop := LaterBallCondition.{u} → BackwardStability.{u} → Desingularization.SemistableReduction.EqualCharHahnFields.ForallStandingHypotheses.{u} fun _ _ gr _ κ _ _ _ _ =>
  TowerWithPushedValuationExists gr.Eb κ → ExistsInductionDatumAtPushedValuation gr.Eb (AbsorbingWords.RealHahnSeriesField κ) → InductionCallAtPushedValuation gr.Eb (AbsorbingWords.RealHahnSeriesField κ) → ConclusionsExceptAxesOfPullback gr.Eb (AbsorbingWords.RealHahnSeriesField κ) →
  RingAlphaBetaOfTightExpansion gr.Eb (AbsorbingWords.RealHahnSeriesField κ) → BallFormsOfPushedNonTightExpansion gr.Eb (AbsorbingWords.RealHahnSeriesField κ) → ExistsToricRefinementRingAlphaBeta gr.Eb (AbsorbingWords.RealHahnSeriesField κ) → PreservedByToricRefinementChain gr.Eb (AbsorbingWords.RealHahnSeriesField κ) →
  FlowExtendsToGaussExtension gr.Eb (AbsorbingWords.RealHahnSeriesField κ) → FormalFlowRadiusProperties gr.Eb (AbsorbingWords.RealHahnSeriesField κ) → TorusInvariantValuationIsGauss gr.Eb (AbsorbingWords.RealHahnSeriesField κ) →
  ∀ (c : ℕ), (∀ c' ≤ c, StabilizingGaussExtensionExistsAtCorank gr.Eb (AbsorbingWords.RealHahnSeriesField κ) c') →
  ∀ (p : ℕ) [Fact p.Prime] [CharP gr.Eb p] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField gr.Eb] [CompleteSpace (AbsorbingWords.RealHahnSeriesField κ)] [IsAlgClosed (AbsorbingWords.RealHahnSeriesField κ)],
  IsLargeExtension gr.Eb (AbsorbingWords.RealHahnSeriesField κ) →
  ∀ (K₀ : IntermediateField gr.Eb (AbsorbingWords.RealHahnSeriesField κ)) (j : ℕ) (T : Fin j → AbsorbingWords.RealHahnSeriesField κ) (N : ℕ) (a : Fin N → AbsorbingWords.RealHahnSeriesField κ) (n : ℕ)
    (St : FlowConfiguration K₀ j T N a n) (t₀ : Fin n) (j₀ : Fin N), AbsorbingWords.StartingFamilyData (St.family t₀) j₀ →
  StabilizingGaussExtensionCorankSucc.InductionDatumHypotheses K₀ T a → corank (adjoinParams K₀ T) = c + 1 →
  ∀ (M : IntermediateField gr.Eb (AbsorbingWords.RealHahnSeriesField κ)) (g : ℝ≥0) (A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing gr.Eb (normValuation (AbsorbingWords.RealHahnSeriesField κ))) (AbsorbingWords.RealHahnSeriesField κ))
    (Ψ : Finset (AbsorbingWords.RealHahnSeriesField κ)), StabilizingGaussExtensionCorankSucc.InductionCallHypotheses K₀ T a M g A Ψ → HasStabilizingGaussExtension gr.Eb (AbsorbingWords.RealHahnSeriesField κ) K₀ j T N a n St M g A Ψ

def TowerPushedExistsOfPushedValuation : Prop := ExistsTowerWithBound.{u} → ExistsPushedGauss.{u} → Desingularization.SemistableReduction.EqualCharHahnFields.ForallStandingHypotheses.{u} fun _ _ gr _ κ _ _ _ _ =>
  FlowFamilyIsEntireLetter gr.Eb (AbsorbingWords.RealHahnSeriesField κ) → FormalFlowRadiusProperties gr.Eb (AbsorbingWords.RealHahnSeriesField κ) → TorusInvariantValuationIsGauss gr.Eb (AbsorbingWords.RealHahnSeriesField κ) → TowerWithPushedValuationExists gr.Eb κ

def PushedValuationExistsOfToric : Prop := ForallHahnField.{u} @TorusInvariantValuationIsGauss → ExistsPushedEmbedding.{u} → ExistsPushedFamilies.{u} → ExistsPushedGauss.{u}

def BallReductionOfJacobianBound : Prop := JacobianBound.{u} → BallAcrossValuations.{u} → LaterBallCondition.{u}

def TowerExistsOfThetaOutput : Prop := Desingularization.SemistableReduction.EqualCharacteristicReduction.EquivariantTranslation.ExistsEquivariantTranslationAction.{u} → ForallHahnField.{u} @ExistsPushTowerOverChart → ExistsTowerWithBound.{u}

theorem inductionStepHahn_of_backwardStability (hAdjoinSameCorankOutput : OutputOfAdjoiningElementOfSameCorank.{u}) (hExistsGaussStartFamily : ExistsGaussStartFamily.{u}) (hPushedCorankInduction : OutputOfPushedValuationAndCorankInduction.{u}) (hBS : LaterBallCondition.{u}) (hBk : BackwardStability.{u})
    (hTP : Desingularization.SemistableReduction.EqualCharHahnFields.ForallStandingHypotheses.{u} fun _ _ gr _ κ _ _ _ _ => TowerWithPushedValuationExists gr.Eb κ)
    (hExistsInductionDatum : ForallHahnField.{u} @ExistsInductionDatumAtPushedValuation) (hLM : ForallHahnField.{u} @InductionCallAtPushedValuation) (hOB : ForallHahnField.{u} @ConclusionsExceptAxesOfPullback) (hTA : ForallHahnField.{u} @RingAlphaBetaOfTightExpansion)
    (hBA : ForallHahnField.{u} @BallFormsOfPushedNonTightExpansion) (hTo : ForallHahnField.{u} @ExistsToricRefinementRingAlphaBeta) (hCK : ForallHahnField.{u} @PreservedByToricRefinementChain) (hFE : ForallHahnField.{u} @FamiliesExtendToGaussExtensions)
    (hAF : ForallHahnField.{u} @FormalFlowRadiusProperties) (hFlowExtendsToGaussExtension : ForallHahnField.{u} @FlowExtendsToGaussExtension) (hTS : ForallHahnField.{u} @StableAtOfTorusComposite) (hTorusInvariantIsGauss : ForallHahnField.{u} @TorusInvariantValuationIsGauss) : InductionStepHahn.{u} := by
  intro kk _ _ gr _ κ _ _ _ _ p₀ _ _ hrk hH c hrec p _ _ _ _ _ hB K₀ j T hE hAI hMonomialUniformization hV hF hcor N a hN ha n St M hM htr g hg A hA Ψ hΨ
  have hS : StabilizingGaussExtensionCorankSucc.InductionDatumHypotheses K₀ T a := ⟨hE, hAI, hMonomialUniformization, hV, hF, hN, ha⟩
  have hC : StabilizingGaussExtensionCorankSucc.InductionCallHypotheses K₀ T a M g A Ψ := ⟨hM, htr, hg, hA, hΨ⟩
  obtain ⟨u₀, St', t₀, j₀, ⟨sd⟩, hS', hcor', M', A', Ψ', hC', hback⟩ :=
    hAdjoinSameCorankOutput hExistsGaussStartFamily kk gr κ p₀ hrk hH (hFE kk gr κ p₀ hrk hH) (hFlowExtendsToGaussExtension kk gr κ p₀ hrk hH) (hAF kk gr κ p₀ hrk hH) (hTorusInvariantIsGauss kk gr κ p₀ hrk hH)
      (hTS kk gr κ p₀ hrk hH) p hB K₀ j T N a n St hS (by omega) M g A Ψ hC
  exact hback (hPushedCorankInduction hBS hBk kk gr κ p₀ hrk hH (hTP kk gr κ p₀ hrk hH) (hExistsInductionDatum kk gr κ p₀ hrk hH) (hLM kk gr κ p₀ hrk hH)
    (hOB kk gr κ p₀ hrk hH) (hTA kk gr κ p₀ hrk hH) (hBA kk gr κ p₀ hrk hH) (hTo kk gr κ p₀ hrk hH) (hCK kk gr κ p₀ hrk hH)
    (hFlowExtendsToGaussExtension kk gr κ p₀ hrk hH) (hAF kk gr κ p₀ hrk hH) (hTorusInvariantIsGauss kk gr κ p₀ hrk hH) c hrec p hB K₀ (j + 1) _ N a (n + 2) St' t₀ j₀ sd hS'
    (hcor'.trans hcor) M' g A' Ψ' hC')

def ForallTowerOverHahnField (P : ∀ {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
    {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} (X : ChartTower p K a FF ℓA) (_ : PushedValuationData X), Prop) : Prop :=
  Desingularization.SemistableReduction.EqualCharHahnFields.ForallStandingHypotheses.{u} fun _ _ gr _ κ _ _ _ p => ∀ (K : IntermediateField gr.Eb (AbsorbingWords.RealHahnSeriesField κ)) (N : ℕ) (a : Fin N → AbsorbingWords.RealHahnSeriesField κ)
    (n : ℕ) (FF : Fin n → ParameterFamily K a) (nA : ℕ) (ℓA : Fin nA → EntireLetter gr.Eb (restrictValuation (normValuation _) K) (AbsorbingWords.RealHahnSeriesField κ) 1)
    (X : ChartTower p K a FF ℓA) (Y : PushedValuationData X), IsRankOneValuedFunctionField gr.Eb (restrictValuation (normValuation _) K) → IsGaussTuple (normValuation _) K.val a 1 → P X Y

def BackwardStabilityOfTowerAndPointExtension : Prop := ForallTowerOverHahnField.{u} (fun X Y => BallDynamics.ExistsDynamics (X := X) (Y := Y)) → ForallTowerOverHahnField.{u} (fun X Y => BallDynamics.ExistsSpecializationWithCharts (X := X) (Y := Y)) →
  ForallTowerOverHahnField.{u} (fun X Y => BallDynamics.ExistsStableToricRefinement (X := X) (Y := Y)) → ForallTowerOverHahnField.{u} (fun X Y => BallDynamics.ExistsMonomialChartOverGaussExtension (X := X) (Y := Y)) →
  ForallHahnField.{u} @ChartPointsExtendToHenselization → ForallHahnField.{u} @PointsExtendToToricRefinement → ForallHahnField.{u} @StabilityProperties → ForallHahnField.{u} @ExistsProductChart → BackwardStability.{u}

def TowerSpecialDescentOfHenselian : Prop := ForallHahnField.{u} @HenselianFunctionValuesMemHenselization → ForallHahnField.{u} (fun k Ω _ _ _ _ => ChartHenselizationIsLocalIdempotent k Ω (normValuation Ω)) →
  ForallTowerOverHahnField.{u} (fun X Y => BallDynamics.Specialization.ExistsSpecialization (X := X) (Y := Y)) → ForallTowerOverHahnField.{u} (fun X Y => BallDynamics.Specialization.ExistsNormPreservingSpecialization (X := X) (Y := Y)) →
  ForallTowerOverHahnField.{u} (fun X Y => BallDynamics.Specialization.ExistsChartAtCenterOfImage (X := X) (Y := Y)) → ForallTowerOverHahnField.{u} (fun X Y => BallDynamics.Specialization.DomainEqUnitBallOfHenselization (X := X) (Y := Y)) →
  ForallTowerOverHahnField.{u} (fun X Y => BallDynamics.ExistsSpecializationWithCharts (X := X) (Y := Y))

theorem backwardStability_of_descent (gB : BackwardStabilityOfTowerAndPointExtension.{u}) (gS : TowerSpecialDescentOfHenselian.{u}) (hD : ForallTowerOverHahnField.{u} (fun X Y => BallDynamics.ExistsDynamics (X := X) (Y := Y)))
    (hT : ForallTowerOverHahnField.{u} (fun X Y => BallDynamics.ExistsStableToricRefinement (X := X) (Y := Y))) (hC2 : ForallTowerOverHahnField.{u} (fun X Y => BallDynamics.ExistsMonomialChartOverGaussExtension (X := X) (Y := Y)))
    (hTh : ForallTowerOverHahnField.{u} (fun X Y => BallDynamics.Specialization.ExistsSpecialization (X := X) (Y := Y))) (hGd : ForallTowerOverHahnField.{u} (fun X Y => BallDynamics.Specialization.ExistsNormPreservingSpecialization (X := X) (Y := Y)))
    (hMC : ForallTowerOverHahnField.{u} (fun X Y => BallDynamics.Specialization.ExistsChartAtCenterOfImage (X := X) (Y := Y))) (hMB : ForallTowerOverHahnField.{u} (fun X Y => BallDynamics.Specialization.DomainEqUnitBallOfHenselization (X := X) (Y := Y)))
    (hHenselValuesHahn : ForallHahnField.{u} @HenselianFunctionValuesMemHenselization) (hLF : ForallHahnField.{u} (fun k Ω _ _ _ _ => ChartHenselizationIsLocalIdempotent k Ω (normValuation Ω))) (hChartPointsExtend : ForallHahnField.{u} @ChartPointsExtendToHenselization)
    (hTP : ForallHahnField.{u} @PointsExtendToToricRefinement) (hStabilityProperties : ForallHahnField.{u} @StabilityProperties) (hP1 : ForallHahnField.{u} @ExistsProductChart) : BackwardStability.{u} :=
  gB hD (gS hHenselValuesHahn hLF hTh hGd hMC hMB) hT hC2 hChartPointsExtend hTP hStabilityProperties hP1

theorem inductionStepHahn_of_equivariantTranslationAction
    (hTh : Desingularization.SemistableReduction.EqualCharacteristicReduction.EquivariantTranslation.ExistsEquivariantTranslationAction.{u}) (hExistsGaussStartFamily : ExistsGaussStartFamily.{u}) (hFE : ForallHahnField.{u} @FamiliesExtendToGaussExtensions)
    (hBk : BackwardStability.{u}) (hPQ : ExistsPushedEmbedding.{u}) (hPF : ExistsPushedFamilies.{u}) (hJB : JacobianBound.{u}) (hBQ : BallAcrossValuations.{u})
    (hE1 : ForallHahnField.{u} @ExistsChartExpNegEpsEqOne) (hFlowExtendsToGaussExtension : ForallHahnField.{u} @FlowExtendsToGaussExtension) (hAT : ForallHahnField.{u} @FlowTransportsAlongEmbedding) (hAL : ForallHahnField.{u} @FlowFamilyIsEntireLetter)
    (hAP : ForallHahnField.{u} @FlowLetterExtensionEvalSeries) (hRB : ForallHahnField.{u} @FlowRingFormIffBallForm) (hToricRefinementForms : ForallHahnField.{u} @FlowRingFormsOfToricRefinement)
    (hUnitFlowCoeff : ForallHahnField.{u} @HasUnitFlowCoeffOfMonomialWitness) (hSA : ForallHahnField.{u} @FlowCoeffsIntegralOfStable)
    (hStabilityProperties : ForallHahnField.{u} @StabilityProperties) (hTorusInvariantIsGauss : ForallHahnField.{u} @TorusInvariantValuationIsGauss) (hTS : ForallHahnField.{u} @StableAtOfTorusComposite) (hTP : ForallHahnField.{u} @PointsExtendToToricRefinement)
    (hTK : ForallHahnField.{u} @ExistsPushTowerOverChart) (hLM : ForallHahnField.{u} @InductionCallAtPushedValuation) (hEU : ForallHahnField.{u} @UniformizerTorusExists)
    (hFormalFlowRadius : ForallHahnField.{u} @FormalFlowRadiusPropertiesOfExistsChartExpNegEpsEqOne) (hAdjoinSameCorank : OutputOfAdjoiningElementOfSameCorank.{u}) (hPushedCorankInduction' : OutputOfPushedValuationAndCorankInduction.{u})
    (hTowerPushedExists : TowerPushedExistsOfPushedValuation.{u}) (hTowerExistsOfTheta : TowerExistsOfThetaOutput.{u}) (hPushedValuationExists : PushedValuationExistsOfToric.{u}) (hBallReduction : BallReductionOfJacobianBound.{u}) (hOutputDescent : ForallHahnField.{u} @OutputDescentOfFamilyExtension)
    (hTightCoordinateLines : ForallHahnField.{u} @TightCoordinateLinesOfStability) (hBallMoveTransfer : ForallHahnField.{u} @BallMoveTransferOfFlowLetterExtensionEvalSeries) (hBallShift : ForallHahnField.{u} @BallFormsOfBallMoveTransferAndRingFormIffBallForm) (hToricEverywhere : ForallHahnField.{u} @ToricEverywhereOfToricRing)
    (hChainCondition : ForallHahnField.{u} @ChainConditionOfStableToricRing) (hEtaOnBase : ForallHahnField.{u} @EtaOnBaseOfToricUnits) (hEtaOnCoordinateLines : ForallHahnField.{u} @EtaOnCoordinateLinesOfExtension) (hEtaOfBaseAndCoordLines : ForallHahnField.{u} @EtaOfBaseAndCoordinateLines) :
    Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily.InductionStepHahn.{u} := by
  have hAF : ForallHahnField.{u} @FormalFlowRadiusProperties := by
    intro kk _ _ gr _ κ _ _ _ _ p _ _ hrk hH
    exact hFormalFlowRadius kk gr κ p hrk hH (hE1 kk gr κ p hrk hH)
  have hExistsInductionDatum : ForallHahnField.{u} @ExistsInductionDatumAtPushedValuation := by
    intro kk _ _ gr _ κ _ _ _ _ p _ _ hrk hH
    exact hEtaOfBaseAndCoordLines kk gr κ p hrk hH (hEtaOnBase kk gr κ p hrk hH (hTorusInvariantIsGauss kk gr κ p hrk hH)) (hEU kk gr κ p hrk hH)
      (hEtaOnCoordinateLines kk gr κ p hrk hH (hFlowExtendsToGaussExtension kk gr κ p hrk hH) (hAT kk gr κ p hrk hH) (hAF kk gr κ p hrk hH))
      (hFE kk gr κ p hrk hH) (hFlowExtendsToGaussExtension kk gr κ p hrk hH) (hAF kk gr κ p hrk hH)
  have hOB : ForallHahnField.{u} @ConclusionsExceptAxesOfPullback := by
    intro kk _ _ gr _ κ _ _ _ _ p _ _ hrk hH
    exact hOutputDescent kk gr κ p hrk hH (hFE kk gr κ p hrk hH) (hStabilityProperties kk gr κ p hrk hH)
  have hTA : ForallHahnField.{u} @RingAlphaBetaOfTightExpansion := by
    intro kk _ _ gr _ κ _ _ _ _ p _ _ hrk hH
    exact hTightCoordinateLines kk gr κ p hrk hH (hFlowExtendsToGaussExtension kk gr κ p hrk hH) (hAF kk gr κ p hrk hH) (hSA kk gr κ p hrk hH) (hUnitFlowCoeff kk gr κ p hrk hH)
  have hBA : ForallHahnField.{u} @BallFormsOfPushedNonTightExpansion := by
    intro kk _ _ gr _ κ _ _ _ _ p _ _ hrk hH
    exact hBallShift kk gr κ p hrk hH (hBallMoveTransfer kk gr κ p hrk hH (hAP kk gr κ p hrk hH)).1
      (hBallMoveTransfer kk gr κ p hrk hH (hAP kk gr κ p hrk hH)).2 (hRB kk gr κ p hrk hH)
  have hTo : ForallHahnField.{u} @ExistsToricRefinementRingAlphaBeta := by
    intro kk _ _ gr _ κ _ _ _ _ p _ _ hrk hH
    exact hToricEverywhere kk gr κ p hrk hH (hRB kk gr κ p hrk hH) (hToricRefinementForms kk gr κ p hrk hH) (hTP kk gr κ p hrk hH)
  have hCK : ForallHahnField.{u} @PreservedByToricRefinementChain := by
    intro kk _ _ gr _ κ _ _ _ _ p _ _ hrk hH
    exact hChainCondition kk gr κ p hrk hH (hStabilityProperties kk gr κ p hrk hH) (hToricRefinementForms kk gr κ p hrk hH)
  have hTPd : Desingularization.SemistableReduction.EqualCharHahnFields.ForallStandingHypotheses.{u} fun _ _ gr _ κ _ _ _ _ => TowerWithPushedValuationExists gr.Eb κ := by
    intro kk _ _ gr _ κ _ _ _ _ p _ _ hrk hH
    exact hTowerPushedExists (hTowerExistsOfTheta hTh hTK) (hPushedValuationExists hTorusInvariantIsGauss hPQ hPF) kk gr κ p hrk hH (hAL kk gr κ p hrk hH) (hAF kk gr κ p hrk hH)
      (hTorusInvariantIsGauss kk gr κ p hrk hH)
  exact inductionStepHahn_of_backwardStability hAdjoinSameCorank hExistsGaussStartFamily hPushedCorankInduction' (hBallReduction hJB hBQ) hBk hTPd hExistsInductionDatum hLM hOB hTA hBA hTo hCK hFE hAF hFlowExtendsToGaussExtension hTS hTorusInvariantIsGauss

end Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily.HahnFieldInduction
