import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.StabilizingGaussExtensionCorank
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FramedShifts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HahnGroundTowers
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.PushedValuationInduction
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.PushedEmbeddings
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.PushTowers
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ChartPointConjugation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.MonomialChartsOverGaussExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.Specializations
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.NormPreservingSpecialization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.GaussTuples.TransportedSeriesDatum
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.GaussTuples.BallMoveTransfer
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.LargeCompleteHahnField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.StartingFamiliesOverValuedGround
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.HahnEmbedding
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.MonomialDivisor
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.EquivFamily
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.LargeExtension
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.StableChartTheorem
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.StabilizingGaussExtensions
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.FramedRing
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.ChartLifting.EmbeddedLocalUniformizationDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.StartingFamily
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ParameterFamilies
noncomputable section
open IntermediateField
open scoped NNReal
universe u

namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InductionOnCorank
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationInduction

def AtHahnField (P : ∀ (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω], Prop) : Prop :=
  Desingularization.SemistableReduction.LevelSubrings.ForallHahnGround.{u} fun _ _ gr κ _ _ _ _ => P gr.Eb (AbsorbingWords.RealHahnSeriesField κ)

section
variable (k κ : Type u) [Field k] [Field κ] [Algebra k (AbsorbingWords.RealHahnSeriesField κ)]

def TowerWithPushedValuationExists : Prop := ∀ [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed κ] (p : ℕ) [Fact p.Prime] [CharP k p] [CompleteSpace (AbsorbingWords.RealHahnSeriesField κ)]
  [IsAlgClosed (AbsorbingWords.RealHahnSeriesField κ)], IsLargeExtension k (AbsorbingWords.RealHahnSeriesField κ) →
  ∀ {K₀ : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)} {j : ℕ} {T : Fin j → AbsorbingWords.RealHahnSeriesField κ} {N : ℕ} {a : Fin N → AbsorbingWords.RealHahnSeriesField κ} {n : ℕ}
    (St : FlowConfiguration K₀ j T N a n) (t₀ : Fin n) (j₀ : Fin N) (_ : AbsorbingWords.StartingFamilyData (St.family t₀) j₀),
    StabilizingGaussExtensionCorankSucc.InductionDatumHypotheses K₀ T a → 0 < corank (adjoinParams K₀ T) →
  ∀ {M : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)} {g : ℝ≥0} {A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation (AbsorbingWords.RealHahnSeriesField κ))) (AbsorbingWords.RealHahnSeriesField κ)} {Ψ : Finset (AbsorbingWords.RealHahnSeriesField κ)},
    StabilizingGaussExtensionCorankSucc.InductionCallHypotheses K₀ T a M g A Ψ →
    ∃ (nA : ℕ) (lA : Fin nA → Fin St.m) (ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation _) (adjoinParams K₀ T)) (AbsorbingWords.RealHahnSeriesField κ) 1)
      (C₁ : ValuationChart (normValuation _) (adjoinParams K₀ T)) (ρA : ℝ≥0),
      Function.Injective lA ∧ (∀ l, ¬ (St.Ax l).IsTightAt (St.Ax l).radius ↔ ∃ i, lA i = l) ∧
      (∀ i, IsLetterOfFamily (St.family (St.fam (lA i))) (St.par (lA i)) (ℓA i) ∧
        ∀ P s, PreservesValuation (normValuation _) P → (∀ i, ‖s i‖ ≤ 1) → ∀ (f z : adjoinParams K₀ T), (z : AbsorbingWords.RealHahnSeriesField κ) = T (St.var (lA i)) →
          (f : AbsorbingWords.RealHahnSeriesField κ) ∈ (St.Ax (lA i)).Sg →
          HasSum (fun e => P (PowerSeries.coeff e ((St.Ax (lA i)).τ f)) * (P z * s 0) ^ e) ((ℓA i).act P s f)) ∧
      1 < ρA ∧ (∀ l, (St.Ax l).radius * ρA < 1) ∧ C₁.HasMonomialDenominatorsOver A ∧
      (∀ l (B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation (AbsorbingWords.RealHahnSeriesField κ))) (AbsorbingWords.RealHahnSeriesField κ)), IsAffineModel (normValuation _) (adjoinParams K₀ T) B → ((St.Ax l).Sg : Set _) = localizationAtCenter (normValuation _) B →
        C₁.HasMonomialDenominatorsOver B) ∧
      ∀ E : Finset (AbsorbingWords.RealHahnSeriesField κ), (∀ x ∈ E, x ∈ adjoinParams K₀ T ∧ x ≠ 0) →
      ∃ (X : ChartTower p (adjoinParams K₀ T) a St.family ℓA) (Y : PushedValuationData X), X.C₁ = C₁ ∧ X.ρA = ρA ∧
        X.ρA * ‖((X.νA : adjoinParams K₀ T) : AbsorbingWords.RealHahnSeriesField κ)‖₊ = 1 ∧ (∀ x ∈ E, X.C₂.IsAdaptedMonomial x) ∧
        (∀ i, X.C₂.IsAdaptedMonomial (T (St.var (lA i)) / ((X.νA : adjoinParams K₀ T) : AbsorbingWords.RealHahnSeriesField κ))) ∧
        IsGaussTuple (normValuation _) (M ⊔ adjoinParams (adjoinParams K₀ T) a).val (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) (Fin.append ![Y.ru] 1)
end

section
variable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def FormalFlowRadiusPropertiesOfExistsChartExpNegEpsEqOne : Prop := ExistsChartExpNegEpsEqOne k Ω → FormalFlowRadiusProperties k Ω
def StabilizingGaussExtensionCorankZeroOfToricRefinement : Prop := FormalFlowRadiusProperties k Ω → FlowCoeffsIntegralOfStable k Ω → HasUnitFlowCoeffOfMonomialWitness k Ω → ExistsStableToricRefinement k Ω (normValuation Ω) → StabilityProperties k Ω → TorusInvariantValuationIsGauss k Ω →
  (∀ [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω], IsLargeExtension k Ω → Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.ExistsToricRefinement k Ω (normValuation Ω)) → StabilizingGaussExtensionCorankZero k Ω
def OutputDescentOfFamilyExtension : Prop := FamiliesExtendToGaussExtensions k Ω → StabilityProperties k Ω → ConclusionsExceptAxesOfPullback k Ω
def TightCoordinateLinesOfStability : Prop := FlowExtendsToGaussExtension k Ω → FormalFlowRadiusProperties k Ω → FlowCoeffsIntegralOfStable k Ω → HasUnitFlowCoeffOfMonomialWitness k Ω → RingAlphaBetaOfTightExpansion k Ω
def BallMoveTransferOfFlowLetterExtensionEvalSeries : Prop := FlowLetterExtensionEvalSeries k Ω → BallMoveTransfer k Ω true ∧ BallMoveTransfer k Ω false
def BallFormsOfBallMoveTransferAndRingFormIffBallForm : Prop := BallMoveTransfer k Ω true → BallMoveTransfer k Ω false → FlowRingFormIffBallForm k Ω → BallFormsOfPushedNonTightExpansion k Ω
def ToricEverywhereOfToricRing : Prop := FlowRingFormIffBallForm k Ω → FlowRingFormsOfToricRefinement k Ω → PointsExtendToToricRefinement k Ω → ExistsToricRefinementRingAlphaBeta k Ω
def ChainConditionOfStableToricRing : Prop := StabilityProperties k Ω → FlowRingFormsOfToricRefinement k Ω → PreservedByToricRefinementChain k Ω
def EtaOnBaseOfToricUnits : Prop := TorusInvariantValuationIsGauss k Ω → ImageFieldTorusCoordinates k Ω
def EtaOnCoordinateLinesOfExtension : Prop := FlowExtendsToGaussExtension k Ω → FlowTransportsAlongEmbedding k Ω → FormalFlowRadiusProperties k Ω → TransportedSeriesDatumExists k Ω
def EtaOfBaseAndCoordinateLines : Prop := ImageFieldTorusCoordinates k Ω → UniformizerTorusExists k Ω → TransportedSeriesDatumExists k Ω → FamiliesExtendToGaussExtensions k Ω → FlowExtendsToGaussExtension k Ω → FormalFlowRadiusProperties k Ω → ExistsInductionDatumAtPushedValuation k Ω
end

def AdjoinElementPreservingCorank : Prop := ExistsStartingFamilyForHahnGround.{u} → Desingularization.SemistableReduction.LevelSubrings.ForallHahnGround.{u} fun _ _ gr κ _ _ _ _ =>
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

def OutputOfInductionOnCorank : Prop := LaterBallLemma.{u} → DescentToLaterChart.{u} → Desingularization.SemistableReduction.LevelSubrings.ForallHahnGround.{u} fun _ _ gr κ _ _ _ _ =>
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

def TowerWithPushedValuationOfTowerExists : Prop := ExistsTowerForHahnGround.{u} → ExistsPushedValuation.{u} → Desingularization.SemistableReduction.LevelSubrings.ForallHahnGround.{u} fun _ _ gr κ _ _ _ _ =>
  FlowFamilyIsEntireLetter gr.Eb (AbsorbingWords.RealHahnSeriesField κ) → FormalFlowRadiusProperties gr.Eb (AbsorbingWords.RealHahnSeriesField κ) → TorusInvariantValuationIsGauss gr.Eb (AbsorbingWords.RealHahnSeriesField κ) → TowerWithPushedValuationExists gr.Eb κ

def PushedValuationExistsOfPushing : Prop := AtHahnField.{u} @TorusInvariantValuationIsGauss → ExistsGaussPushPoint.{u} → ExistsPushedTower.{u} → ExistsPushedValuation.{u}
def BallInductionOfJacobianBound : Prop := JacobianBound.{u} → BallLemmaAcrossValuations.{u} → LaterBallLemma.{u}
def TowerExistsOfThetaOutput : Prop := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ExistsThetaLetterOverValuedGround.{u} → AtHahnField.{u} @ExistsPushTowerOverChart → ExistsTowerForHahnGround.{u}

theorem inductionStep_of_atHahnField (hAdjoinElementPreservingCorank : AdjoinElementPreservingCorank.{u}) (hExistsStartingFamily : ExistsStartingFamilyForHahnGround.{u}) (hOutputOfInductionOnCorank : OutputOfInductionOnCorank.{u}) (hBS : LaterBallLemma.{u}) (hBk : DescentToLaterChart.{u})
    (hTP : Desingularization.SemistableReduction.LevelSubrings.ForallHahnGround.{u} fun _ _ gr κ _ _ _ _ => TowerWithPushedValuationExists gr.Eb κ)
    (hExistsInductionDatum : AtHahnField.{u} @ExistsInductionDatumAtPushedValuation) (hLM : AtHahnField.{u} @InductionCallAtPushedValuation) (hOB : AtHahnField.{u} @ConclusionsExceptAxesOfPullback) (hTA : AtHahnField.{u} @RingAlphaBetaOfTightExpansion)
    (hBA : AtHahnField.{u} @BallFormsOfPushedNonTightExpansion) (hTo : AtHahnField.{u} @ExistsToricRefinementRingAlphaBeta) (hCK : AtHahnField.{u} @PreservedByToricRefinementChain) (hFE : AtHahnField.{u} @FamiliesExtendToGaussExtensions)
    (hAF : AtHahnField.{u} @FormalFlowRadiusProperties) (hFlowExtendsToGauss : AtHahnField.{u} @FlowExtendsToGaussExtension) (hTS : AtHahnField.{u} @StableAtOfTorusComposite) (hTorusInvariantValIsGauss : AtHahnField.{u} @TorusInvariantValuationIsGauss) : StabilizingGaussExtensionCorankSuccForHahnGround.{u} := by
  intro kk _ _ gr κ _ _ _ _ p₀ _ _ hrk hH c hrec p _ _ _ _ _ hB K₀ j T hE hAI hLocalUniformization hV hF hcor N a hN ha n St M hM htr g hg A hA Ψ hΨ
  have hS : StabilizingGaussExtensionCorankSucc.InductionDatumHypotheses K₀ T a := ⟨hE, hAI, hLocalUniformization, hV, hF, hN, ha⟩
  have hC : StabilizingGaussExtensionCorankSucc.InductionCallHypotheses K₀ T a M g A Ψ := ⟨hM, htr, hg, hA, hΨ⟩
  obtain ⟨u₀, St', t₀, j₀, ⟨sd⟩, hS', hcor', M', A', Ψ', hC', hback⟩ :=
    hAdjoinElementPreservingCorank hExistsStartingFamily kk gr κ p₀ hrk hH (hFE kk gr κ p₀ hrk hH) (hFlowExtendsToGauss kk gr κ p₀ hrk hH) (hAF kk gr κ p₀ hrk hH) (hTorusInvariantValIsGauss kk gr κ p₀ hrk hH)
      (hTS kk gr κ p₀ hrk hH) p hB K₀ j T N a n St hS (by omega) M g A Ψ hC
  exact hback (hOutputOfInductionOnCorank hBS hBk kk gr κ p₀ hrk hH (hTP kk gr κ p₀ hrk hH) (hExistsInductionDatum kk gr κ p₀ hrk hH) (hLM kk gr κ p₀ hrk hH)
    (hOB kk gr κ p₀ hrk hH) (hTA kk gr κ p₀ hrk hH) (hBA kk gr κ p₀ hrk hH) (hTo kk gr κ p₀ hrk hH) (hCK kk gr κ p₀ hrk hH)
    (hFlowExtendsToGauss kk gr κ p₀ hrk hH) (hAF kk gr κ p₀ hrk hH) (hTorusInvariantValIsGauss kk gr κ p₀ hrk hH) c hrec p hB K₀ (j + 1) _ N a (n + 2) St' t₀ j₀ sd hS'
    (hcor'.trans hcor) M' g A' Ψ' hC')

theorem inductionBase_of_atHahnField (hG : AtHahnField.{u} @StabilizingGaussExtensionCorankZeroOfToricRefinement) (hAF : AtHahnField.{u} @FormalFlowRadiusProperties) (hSA : AtHahnField.{u} @FlowCoeffsIntegralOfStable) (hUnitFlowCoeffOfMonomial : AtHahnField.{u} @HasUnitFlowCoeffOfMonomialWitness)
    (hL : AtHahnField.{u} fun k Ω _ _ _ _ => ExistsStableToricRefinement k Ω (normValuation Ω)) (hStabilityProperties : AtHahnField.{u} @StabilityProperties) (hTorusInvariantValIsGauss : AtHahnField.{u} @TorusInvariantValuationIsGauss)
    (hTc : AtHahnField.{u} fun k Ω _ _ _ _ => ∀ [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω], IsLargeExtension k Ω → Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.ExistsToricRefinement k Ω (normValuation Ω)) : StabilizingGaussExtensionCorankZeroForHahnGround.{u} := by
  intro kk _ _ gr κ _ _ _ _ p _ _ hrk hH
  exact hG kk gr κ p hrk hH (hAF kk gr κ p hrk hH) (hSA kk gr κ p hrk hH) (hUnitFlowCoeffOfMonomial kk gr κ p hrk hH) (hL kk gr κ p hrk hH)
    (hStabilityProperties kk gr κ p hrk hH) (hTorusInvariantValIsGauss kk gr κ p hrk hH) (hTc kk gr κ p hrk hH)

def AtTower (P : ∀ {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
    {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} (X : ChartTower p K a FF ℓA) (_ : PushedValuationData X), Prop) : Prop :=
  Desingularization.SemistableReduction.LevelSubrings.ForallHahnGround.{u} fun _ _ gr κ _ _ _ p => ∀ (K : IntermediateField gr.Eb (AbsorbingWords.RealHahnSeriesField κ)) (N : ℕ) (a : Fin N → AbsorbingWords.RealHahnSeriesField κ)
    (n : ℕ) (FF : Fin n → ParameterFamily K a) (nA : ℕ) (ℓA : Fin nA → EntireLetter gr.Eb (restrictValuation (normValuation _) K) (AbsorbingWords.RealHahnSeriesField κ) 1)
    (X : ChartTower p K a FF ℓA) (Y : PushedValuationData X), IsRankOneValuedFunctionField gr.Eb (restrictValuation (normValuation _) K) → IsGaussTuple (normValuation _) K.val a 1 → P X Y

def DescentOfComponents : Prop := AtTower.{u} (fun X Y => BallDynamics.ExistsDynamics (X := X) (Y := Y)) → AtTower.{u} (fun X Y => BallDynamics.ExistsSpecializationWithCharts (X := X) (Y := Y)) →
  AtTower.{u} (fun X Y => BallDynamics.ExistsStableToricRefinement (X := X) (Y := Y)) → AtTower.{u} (fun X Y => BallDynamics.ExistsMonomialChartOverGaussExtension (X := X) (Y := Y)) →
  AtHahnField.{u} @ChartPointsExtendToHenselization → AtHahnField.{u} @PointsExtendToToricRefinement → AtHahnField.{u} @StabilityProperties → AtHahnField.{u} @ExistsProductChart → DescentToLaterChart.{u}

def DescentSpecialOfHensel : Prop := AtHahnField.{u} @HenselianFunctionValuesMemHenselization → AtHahnField.{u} (fun k Ω _ _ _ _ => ChartHenselizationIsLocalIdempotent k Ω (normValuation Ω)) →
  AtTower.{u} (fun X Y => BallDynamics.Specialization.ExistsSpecialization (X := X) (Y := Y)) → AtTower.{u} (fun X Y => BallDynamics.Specialization.ExistsNormPreservingSpecialization (X := X) (Y := Y)) →
  AtTower.{u} (fun X Y => BallDynamics.Specialization.ExistsChartAtCenterOfImage (X := X) (Y := Y)) → AtTower.{u} (fun X Y => BallDynamics.Specialization.DomainEqUnitBallOfHenselization (X := X) (Y := Y)) →
  AtTower.{u} (fun X Y => BallDynamics.ExistsSpecializationWithCharts (X := X) (Y := Y))

theorem backward_of_atTowers (gB : DescentOfComponents.{u}) (gS : DescentSpecialOfHensel.{u}) (hD : AtTower.{u} (fun X Y => BallDynamics.ExistsDynamics (X := X) (Y := Y)))
    (hT : AtTower.{u} (fun X Y => BallDynamics.ExistsStableToricRefinement (X := X) (Y := Y))) (hC2 : AtTower.{u} (fun X Y => BallDynamics.ExistsMonomialChartOverGaussExtension (X := X) (Y := Y)))
    (hTh : AtTower.{u} (fun X Y => BallDynamics.Specialization.ExistsSpecialization (X := X) (Y := Y))) (hGd : AtTower.{u} (fun X Y => BallDynamics.Specialization.ExistsNormPreservingSpecialization (X := X) (Y := Y)))
    (hMC : AtTower.{u} (fun X Y => BallDynamics.Specialization.ExistsChartAtCenterOfImage (X := X) (Y := Y))) (hMB : AtTower.{u} (fun X Y => BallDynamics.Specialization.DomainEqUnitBallOfHenselization (X := X) (Y := Y)))
    (hHenselValuesHahn : AtHahnField.{u} @HenselianFunctionValuesMemHenselization) (hLF : AtHahnField.{u} (fun k Ω _ _ _ _ => ChartHenselizationIsLocalIdempotent k Ω (normValuation Ω))) (hChartPointsExtend : AtHahnField.{u} @ChartPointsExtendToHenselization)
    (hTP : AtHahnField.{u} @PointsExtendToToricRefinement) (hStabilityProperties : AtHahnField.{u} @StabilityProperties) (hP1 : AtHahnField.{u} @ExistsProductChart) : DescentToLaterChart.{u} :=
  gB hD (gS hHenselValuesHahn hLF hTh hGd hMC hMB) hT hC2 hChartPointsExtend hTP hStabilityProperties hP1

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InductionOnCorank

namespace Desingularization.SemistableReduction.LevelSubrings
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InductionOnCorank

def StableChartTheoremHahn : Prop := ForallHahnGround.{u} fun _ _ g κ _ _ _ _ =>
  ∀ (K₀ : IntermediateField g.Eb (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ)) (j : ℕ) (T : Fin j → Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ), Algebra.EssFiniteType g.Eb K₀ →
  AlgebraicIndependent K₀ T → ImagesHaveExtensionProperty K₀ → IsFull (normValuation (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ)) (adjoinRange K₀ T) → ExistsStableChartOverGaussExtension g (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) K₀ T

def ExistsIsometricEmbeddingHahn : Prop := ForallHahnGround.{u} fun _ _ g κ _ _ _ _ =>
  ∀ (K : Type u) [Field K] [Algebra g.Eb K], Algebra.trdeg g.Eb K < Cardinal.aleph0 →
    ∀ v : Valuation K ℝ≥0, (∀ c : g.Eb, v (algebraMap g.Eb K c) = g.vE c) →
      ∃ P : K →ₐ[g.Eb] Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ, ∀ f, ‖P f‖₊ = v f

def StableChartTheoremHahnOfInduction : Prop := ForallHahnGround.{u} fun _ _ g κ _ _ _ p => ∀ [Fact p.Prime] [CharP g.Eb p], IsAmbientField g (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) →
  Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsLargeExtension g.Eb (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) →
  Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionExists g.Eb (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FormalFlowRadiusProperties g.Eb (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FamiliesExtendToGaussExtensions g.Eb (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) →
  Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FlowExtendsToGaussExtension g.Eb (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) → Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.DivisorOfMonomialIsMonomial g.Eb (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation _) →
  Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.TorusInvariantValuationIsGauss g.Eb (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExistsFramedShiftOfCoordinateShift g.Eb (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) →
  ∀ (K₀ : IntermediateField g.Eb (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ)) (j : ℕ) (T : Fin j → Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ), Algebra.EssFiniteType g.Eb K₀ →
  AlgebraicIndependent K₀ T → ImagesHaveExtensionProperty K₀ → IsFull (normValuation (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ)) (adjoinRange K₀ T) → ExistsStableChartOverGaussExtension g (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) K₀ T

theorem stableChartTheoremHahn_of_induction (hBig : HahnFieldIsAmbient.{u}) (hStableChartHahnOfInduction : StableChartTheoremHahnOfInduction.{u}) (hb : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankZeroForHahnGround.{u}) (hs : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSuccForHahnGround.{u})
    (hAF : AtHahnField.{u} @Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FormalFlowRadiusProperties) (hFE : AtHahnField.{u} @Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FamiliesExtendToGaussExtensions) (hFlowExtendsToGauss : AtHahnField.{u} @Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FlowExtendsToGaussExtension)
    (hDv : AtHahnField.{u} fun k Ω _ _ _ _ => Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.DivisorOfMonomialIsMonomial k Ω (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (hTorusInvariantValIsGauss : AtHahnField.{u} @Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.TorusInvariantValuationIsGauss)
    (hLC : AtHahnField.{u} @Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExistsFramedShiftOfCoordinateShift) : StableChartTheoremHahn.{u} := by
  intro kk _ _ gr κ _ _ _ _ p _ _ hrk hH
  have : CharP gr.Eb p := charP_of_injective_algebraMap (algebraMap kk gr.Eb).injective p
  exact hStableChartHahnOfInduction kk gr κ p hrk hH (hBig kk gr κ p hrk hH) (isLargeExtension_of_isAmbientField gr _ (hBig kk gr κ p hrk hH))
    (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.stabilizingGaussExtensionExists_hahnField hb hs kk gr κ p hrk hH)
    (hAF kk gr κ p hrk hH) (hFE kk gr κ p hrk hH) (hFlowExtendsToGauss kk gr κ p hrk hH) (hDv kk gr κ p hrk hH) (hTorusInvariantValIsGauss kk gr κ p hrk hH)
    (hLC kk gr κ p hrk hH)

open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationInduction in
theorem stableChartTheoremHahn_of_components
    (hBig : HahnFieldIsAmbient.{u}) (hTh : Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ExistsThetaLetterOverValuedGround.{u}) (hExistsStartingFamily : ExistsStartingFamilyForHahnGround.{u}) (hFE : AtHahnField.{u} @FamiliesExtendToGaussExtensions)
    (hBk : DescentToLaterChart.{u}) (hPQ : ExistsGaussPushPoint.{u}) (hPF : ExistsPushedTower.{u}) (hJB : JacobianBound.{u}) (hBQ : BallLemmaAcrossValuations.{u})
    (hE1 : AtHahnField.{u} @ExistsChartExpNegEpsEqOne) (hFlowExtendsToGauss : AtHahnField.{u} @FlowExtendsToGaussExtension) (hAT : AtHahnField.{u} @FlowTransportsAlongEmbedding) (hAL : AtHahnField.{u} @FlowFamilyIsEntireLetter)
    (hAP : AtHahnField.{u} @FlowLetterExtensionEvalSeries) (hLC : AtHahnField.{u} @ExistsFramedShiftOfCoordinateShift) (hRB : AtHahnField.{u} @FlowRingFormIffBallForm) (hRingFormsToric : AtHahnField.{u} @FlowRingFormsOfToricRefinement)
    (hUnitFlowCoeffOfMonomial : AtHahnField.{u} @HasUnitFlowCoeffOfMonomialWitness) (hSA : AtHahnField.{u} @FlowCoeffsIntegralOfStable)
    (hL : AtHahnField.{u} fun k Ω _ _ _ _ => ExistsStableToricRefinement k Ω (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (hStabilityProperties : AtHahnField.{u} @StabilityProperties) (hTorusInvariantValIsGauss : AtHahnField.{u} @TorusInvariantValuationIsGauss)
    (hTS : AtHahnField.{u} @StableAtOfTorusComposite) (hTP : AtHahnField.{u} @PointsExtendToToricRefinement) (hDv : AtHahnField.{u} fun k Ω _ _ _ _ => Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.DivisorOfMonomialIsMonomial k Ω (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))
    (hTc : AtHahnField.{u} fun k Ω _ _ _ _ => ∀ [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω], IsLargeExtension k Ω → Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.ExistsToricRefinement k Ω (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))
    (hTK : AtHahnField.{u} @ExistsPushTowerOverChart) (hLM : AtHahnField.{u} @InductionCallAtPushedValuation) (hEU : AtHahnField.{u} @UniformizerTorusExists)
    (gStableChartHahnOfInduction : StableChartTheoremHahnOfInduction.{u}) (hFormalFlowRadius : AtHahnField.{u} @FormalFlowRadiusPropertiesOfExistsChartExpNegEpsEqOne) (gB : AtHahnField.{u} @StabilizingGaussExtensionCorankZeroOfToricRefinement) (hAdjoinElementPreservingCorank' : AdjoinElementPreservingCorank.{u}) (hOutputOfInductionOnCorank' : OutputOfInductionOnCorank.{u})
    (hTowerWithPushedValuation : TowerWithPushedValuationOfTowerExists.{u}) (hTowerExistsOfThetaOutput : TowerExistsOfThetaOutput.{u}) (hPushedValuationExists : PushedValuationExistsOfPushing.{u}) (hBallInductionOfJacobianBound : BallInductionOfJacobianBound.{u}) (hOutputDescent : AtHahnField.{u} @OutputDescentOfFamilyExtension)
    (hTightCoordinateLines : AtHahnField.{u} @TightCoordinateLinesOfStability) (hLetterShiftBridges : AtHahnField.{u} @BallMoveTransferOfFlowLetterExtensionEvalSeries) (hBallFormsOfBallMoveTransfer : AtHahnField.{u} @BallFormsOfBallMoveTransferAndRingFormIffBallForm) (hToricEverywhere : AtHahnField.{u} @ToricEverywhereOfToricRing)
    (hChainCondition : AtHahnField.{u} @ChainConditionOfStableToricRing) (hEtaOnBase : AtHahnField.{u} @EtaOnBaseOfToricUnits) (hEtaOnCoordinateLines : AtHahnField.{u} @EtaOnCoordinateLinesOfExtension) (hEtaOfBaseAndCoordinateLines : AtHahnField.{u} @EtaOfBaseAndCoordinateLines) :
    StableChartTheoremHahn.{u} := by
  have hAF : AtHahnField.{u} @FormalFlowRadiusProperties := by
    intro kk _ _ gr κ _ _ _ _ p _ _ hrk hH
    exact hFormalFlowRadius kk gr κ p hrk hH (hE1 kk gr κ p hrk hH)
  have hExistsInductionDatum : AtHahnField.{u} @ExistsInductionDatumAtPushedValuation := by
    intro kk _ _ gr κ _ _ _ _ p _ _ hrk hH
    exact hEtaOfBaseAndCoordinateLines kk gr κ p hrk hH (hEtaOnBase kk gr κ p hrk hH (hTorusInvariantValIsGauss kk gr κ p hrk hH)) (hEU kk gr κ p hrk hH)
      (hEtaOnCoordinateLines kk gr κ p hrk hH (hFlowExtendsToGauss kk gr κ p hrk hH) (hAT kk gr κ p hrk hH) (hAF kk gr κ p hrk hH))
      (hFE kk gr κ p hrk hH) (hFlowExtendsToGauss kk gr κ p hrk hH) (hAF kk gr κ p hrk hH)
  have hOB : AtHahnField.{u} @ConclusionsExceptAxesOfPullback := by
    intro kk _ _ gr κ _ _ _ _ p _ _ hrk hH
    exact hOutputDescent kk gr κ p hrk hH (hFE kk gr κ p hrk hH) (hStabilityProperties kk gr κ p hrk hH)
  have hTA : AtHahnField.{u} @RingAlphaBetaOfTightExpansion := by
    intro kk _ _ gr κ _ _ _ _ p _ _ hrk hH
    exact hTightCoordinateLines kk gr κ p hrk hH (hFlowExtendsToGauss kk gr κ p hrk hH) (hAF kk gr κ p hrk hH) (hSA kk gr κ p hrk hH) (hUnitFlowCoeffOfMonomial kk gr κ p hrk hH)
  have hBA : AtHahnField.{u} @BallFormsOfPushedNonTightExpansion := by
    intro kk _ _ gr κ _ _ _ _ p _ _ hrk hH
    exact hBallFormsOfBallMoveTransfer kk gr κ p hrk hH (hLetterShiftBridges kk gr κ p hrk hH (hAP kk gr κ p hrk hH)).1
      (hLetterShiftBridges kk gr κ p hrk hH (hAP kk gr κ p hrk hH)).2 (hRB kk gr κ p hrk hH)
  have hTo : AtHahnField.{u} @ExistsToricRefinementRingAlphaBeta := by
    intro kk _ _ gr κ _ _ _ _ p _ _ hrk hH
    exact hToricEverywhere kk gr κ p hrk hH (hRB kk gr κ p hrk hH) (hRingFormsToric kk gr κ p hrk hH) (hTP kk gr κ p hrk hH)
  have hCK : AtHahnField.{u} @PreservedByToricRefinementChain := by
    intro kk _ _ gr κ _ _ _ _ p _ _ hrk hH
    exact hChainCondition kk gr κ p hrk hH (hStabilityProperties kk gr κ p hrk hH) (hRingFormsToric kk gr κ p hrk hH)
  have hTPd : ForallHahnGround.{u} fun _ _ gr κ _ _ _ _ => TowerWithPushedValuationExists gr.Eb κ := by
    intro kk _ _ gr κ _ _ _ _ p _ _ hrk hH
    exact hTowerWithPushedValuation (hTowerExistsOfThetaOutput hTh hTK) (hPushedValuationExists hTorusInvariantValIsGauss hPQ hPF) kk gr κ p hrk hH (hAL kk gr κ p hrk hH) (hAF kk gr κ p hrk hH)
      (hTorusInvariantValIsGauss kk gr κ p hrk hH)
  exact stableChartTheoremHahn_of_induction hBig gStableChartHahnOfInduction (inductionBase_of_atHahnField gB hAF hSA hUnitFlowCoeffOfMonomial hL hStabilityProperties hTorusInvariantValIsGauss hTc)
    (inductionStep_of_atHahnField hAdjoinElementPreservingCorank' hExistsStartingFamily hOutputOfInductionOnCorank' (hBallInductionOfJacobianBound hJB hBQ) hBk hTPd hExistsInductionDatum hLM hOB hTA hBA hTo hCK hFE hAF hFlowExtendsToGauss hTS hTorusInvariantValIsGauss) hAF hFE hFlowExtendsToGauss hDv hTorusInvariantValIsGauss hLC

end Desingularization.SemistableReduction.LevelSubrings
