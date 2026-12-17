import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.StableChartHahnComponents
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HahnEmbeddings.UniversalHahnDomain
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HahnEmbeddings.ResidueCharacteristic
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HahnEmbeddings.FlowRadiusInductionBase
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FormalFlows
import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.CorankInductionReduction
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.HahnInductionDefs
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.StartOverField
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.TowerWithBound
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.ToricRefinementStable
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.BackwardStabilityDefs
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.PushedEmbeddingDefs
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.TowerOverFieldDefs
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.CorankInductionUnfold
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.StabilizingGaussExtensions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.ChartDescent
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.MoveSystem
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.EntireAdditiveLetter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.CorankInductionDefs
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LargeAndComplete
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ShiftRadiusAndMultiLetter
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
noncomputable section
open IntermediateField
open scoped NNReal
universe u

namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation.HahnFieldInduction
open Desingularization.SemistableReduction.TerminalPresentations hiding AbsorbingWords.RealHahnSeriesField AbsorbingWords.StartingFamilyData
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InductionOnCorank
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationInduction

def IsTrueAtHahnField (P : ∀ (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω], Prop) : Prop :=
  Desingularization.SemistableReduction.MixedCharHahnFields.ForallHahnEmbeddingOfInfiniteTranscendence.{u} fun _ _ gr κ _ _ _ _ _ => P gr.Eb (OfResidueField κ)

section
variable (k κ : Type u) [Field k] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k (OfResidueField κ)]

def ExistsTowerAndPushedValuation : Prop := ∀ [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed κ] (p : ℕ) [Fact p.Prime] (_ : normValuation (OfResidueField κ) ((p : ℕ) : OfResidueField κ) < 1) [CompleteSpace (OfResidueField κ)]
  [IsAlgClosed (OfResidueField κ)], IsLargeExtension k (OfResidueField κ) →
  ∀ {K₀ : IntermediateField k (OfResidueField κ)} {j : ℕ} {T : Fin j → OfResidueField κ} {N : ℕ} {a : Fin N → OfResidueField κ} {n : ℕ}
    (St : FlowConfiguration K₀ j T N a n) (t₀ : Fin n) (j₀ : Fin N) (_ : LetterWord.EntireAdditiveLetterData (St.family t₀) j₀),
    StabilizingGaussExtensionCorankSucc.InductionDatumHypotheses K₀ T a → 0 < corank (adjoinParams K₀ T) →
  ∀ {M : IntermediateField k (OfResidueField κ)} {g : ℝ≥0} {A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation (OfResidueField κ))) (OfResidueField κ)} {Ψ : Finset (OfResidueField κ)},
    StabilizingGaussExtensionCorankSucc.InductionCallHypotheses K₀ T a M g A Ψ →
    ∃ (nA : ℕ) (lA : Fin nA → Fin St.m) (ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation _) (adjoinParams K₀ T)) (OfResidueField κ) 1)
      (C₁ : ValuationChart (normValuation _) (adjoinParams K₀ T)) (ρA : ℝ≥0),
      Function.Injective lA ∧ (∀ l, ¬ (St.Ax l).IsTightAt (St.Ax l).radius ↔ ∃ i, lA i = l) ∧
      (∀ i, IsLetterOfFamily (St.family (St.fam (lA i))) (St.par (lA i)) (ℓA i) ∧
        ∀ P s, PreservesValuation (normValuation _) P → (∀ i, ‖s i‖ ≤ 1) → ∀ (f z : adjoinParams K₀ T), (z : OfResidueField κ) = T (St.var (lA i)) →
          (f : OfResidueField κ) ∈ (St.Ax (lA i)).Sg →
          HasSum (fun e => P (PowerSeries.coeff e ((St.Ax (lA i)).τ f)) * (P z * s 0) ^ e) ((ℓA i).act P s f)) ∧
      1 < ρA ∧ (∀ l, (St.Ax l).radius * ρA < 1) ∧ C₁.HasMonomialDenominatorsOver A ∧
      (∀ l (B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation (OfResidueField κ))) (OfResidueField κ)), IsAffineModel (normValuation _) (adjoinParams K₀ T) B → ((St.Ax l).Sg : Set _) = localizationAtCenter (normValuation _) B →
        C₁.HasMonomialDenominatorsOver B) ∧
      ∀ E : Finset (OfResidueField κ), (∀ x ∈ E, x ∈ adjoinParams K₀ T ∧ x ≠ 0) →
      ∃ (X : ChartTower p (adjoinParams K₀ T) a St.family ℓA) (Y : PushedValuationData X), X.C₁ = C₁ ∧ X.ρA = ρA ∧
        X.ρA * ‖((X.νA : adjoinParams K₀ T) : OfResidueField κ)‖₊ = 1 ∧ (∀ x ∈ E, X.C₂.IsAdaptedMonomial x) ∧
        (∀ i, X.C₂.IsAdaptedMonomial (T (St.var (lA i)) / ((X.νA : adjoinParams K₀ T) : OfResidueField κ))) ∧
        IsGaussTuple (normValuation _) (M ⊔ adjoinParams (adjoinParams K₀ T) a).val (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) (Fin.append ![Y.ru] 1)
end

def ExistsAdjoinedElementWithStartData : Prop := ExistsStartOverField.{u} → Desingularization.SemistableReduction.MixedCharHahnFields.ForallHahnEmbeddingOfInfiniteTranscendence.{u} fun _ _ gr κ _ _ _ _ _ =>
  FamiliesExtendToGaussExtensions gr.Eb (OfResidueField κ) → FlowExtendsToGaussExtension gr.Eb (OfResidueField κ) → FormalFlowRadiusProperties gr.Eb (OfResidueField κ) → TorusInvariantValuationIsGauss gr.Eb (OfResidueField κ) →
  StableAtOfTorusComposite gr.Eb (OfResidueField κ) →
  ∀ (p : ℕ) [Fact p.Prime] (_ : normValuation (OfResidueField κ) ((p : ℕ) : OfResidueField κ) < 1) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField gr.Eb] [CompleteSpace (OfResidueField κ)] [IsAlgClosed (OfResidueField κ)],
  IsLargeExtension gr.Eb (OfResidueField κ) →
  ∀ (K₀ : IntermediateField gr.Eb (OfResidueField κ)) (j : ℕ) (T : Fin j → OfResidueField κ) (N : ℕ) (a : Fin N → OfResidueField κ) (n : ℕ)
    (St : FlowConfiguration K₀ j T N a n), StabilizingGaussExtensionCorankSucc.InductionDatumHypotheses K₀ T a → 0 < corank (adjoinParams K₀ T) →
  ∀ (M : IntermediateField gr.Eb (OfResidueField κ)) (g : ℝ≥0) (A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing gr.Eb (normValuation (OfResidueField κ))) (OfResidueField κ))
    (Ψ : Finset (OfResidueField κ)), StabilizingGaussExtensionCorankSucc.InductionCallHypotheses K₀ T a M g A Ψ →
    ∃ (u₀ : OfResidueField κ) (St' : FlowConfiguration K₀ (j + 1) (Fin.append T ![u₀]) N a (n + 2)) (t₀ : Fin (n + 2)) (j₀ : Fin N),
      Nonempty (LetterWord.EntireAdditiveLetterData (St'.family t₀) j₀) ∧ StabilizingGaussExtensionCorankSucc.InductionDatumHypotheses K₀ (Fin.append T ![u₀]) a ∧
      corank (adjoinParams K₀ (Fin.append T ![u₀])) = corank (adjoinParams K₀ T) ∧
      ∃ (M' : IntermediateField gr.Eb (OfResidueField κ)) (A' : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing gr.Eb (normValuation (OfResidueField κ))) (OfResidueField κ))
        (Ψ' : Finset (OfResidueField κ)), StabilizingGaussExtensionCorankSucc.InductionCallHypotheses K₀ (Fin.append T ![u₀]) a M' g A' Ψ' ∧
        (HasStabilizingGaussExtension gr.Eb (OfResidueField κ) K₀ (j + 1) (Fin.append T ![u₀]) N a (n + 2) St' M' g A' Ψ' →
          HasStabilizingGaussExtension gr.Eb (OfResidueField κ) K₀ j T N a n St M g A Ψ)

def OutputAtStartDataFromSmallerCorank : Prop := LaterGaussExtensionHasBallProperty.{u} → BackwardStability.{u} → Desingularization.SemistableReduction.MixedCharHahnFields.ForallHahnEmbeddingOfInfiniteTranscendence.{u} fun _ _ gr κ _ _ _ _ _ =>
  ExistsTowerAndPushedValuation gr.Eb κ → ExistsInductionDatumAtPushedValuation gr.Eb (OfResidueField κ) → InductionCallAtPushedValuation gr.Eb (OfResidueField κ) → ConclusionsExceptAxesOfPullback gr.Eb (OfResidueField κ) →
  RingAlphaBetaOfTightExpansion gr.Eb (OfResidueField κ) → BallFormsOfPushedNonTightExpansion gr.Eb (OfResidueField κ) → ExistsToricRefinementRingAlphaBeta gr.Eb (OfResidueField κ) → PreservedByToricRefinementChain gr.Eb (OfResidueField κ) →
  FlowExtendsToGaussExtension gr.Eb (OfResidueField κ) → FormalFlowRadiusProperties gr.Eb (OfResidueField κ) → TorusInvariantValuationIsGauss gr.Eb (OfResidueField κ) →
  ∀ (c : ℕ), (∀ c' ≤ c, InductionAt gr.Eb (OfResidueField κ) c') →
  ∀ (p : ℕ) [Fact p.Prime] (_ : normValuation (OfResidueField κ) ((p : ℕ) : OfResidueField κ) < 1) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField gr.Eb] [CompleteSpace (OfResidueField κ)] [IsAlgClosed (OfResidueField κ)],
  IsLargeExtension gr.Eb (OfResidueField κ) →
  ∀ (K₀ : IntermediateField gr.Eb (OfResidueField κ)) (j : ℕ) (T : Fin j → OfResidueField κ) (N : ℕ) (a : Fin N → OfResidueField κ) (n : ℕ)
    (St : FlowConfiguration K₀ j T N a n) (t₀ : Fin n) (j₀ : Fin N), LetterWord.EntireAdditiveLetterData (St.family t₀) j₀ →
  StabilizingGaussExtensionCorankSucc.InductionDatumHypotheses K₀ T a → corank (adjoinParams K₀ T) = c + 1 →
  ∀ (M : IntermediateField gr.Eb (OfResidueField κ)) (g : ℝ≥0) (A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing gr.Eb (normValuation (OfResidueField κ))) (OfResidueField κ))
    (Ψ : Finset (OfResidueField κ)), StabilizingGaussExtensionCorankSucc.InductionCallHypotheses K₀ T a M g A Ψ → HasStabilizingGaussExtension gr.Eb (OfResidueField κ) K₀ j T N a n St M g A Ψ

def ExistsTowerAndPushedValuationFromLetters : Prop := ExistsTowerWithBound.{u} → ExistsPushedEmbedding.{u} → Desingularization.SemistableReduction.MixedCharHahnFields.ForallHahnEmbeddingOfInfiniteTranscendence.{u} fun _ _ gr κ _ _ _ _ _ =>
  FlowFamilyIsEntireLetter gr.Eb (OfResidueField κ) → FormalFlowRadiusProperties gr.Eb (OfResidueField κ) → TorusInvariantValuationIsGauss gr.Eb (OfResidueField κ) → ExistsTowerAndPushedValuation gr.Eb κ

def ExistsPushedEmbeddingOfGenericPreEmbedding : Prop := IsTrueAtHahnField.{u} @TorusInvariantValuationIsGauss → ExistsGenericPreEmbedding.{u} → ExistsPushedFamilies.{u} → ExistsPushedEmbedding.{u}

def BallReductionFromJacobianBound : Prop := JacobianBound.{u} → BallLemmaAcrossValuations.{u} → LaterGaussExtensionHasBallProperty.{u}

def TowerExistsFromThetaOutput : Prop := Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ExistsEquivariantMultiLetter.{u} → IsTrueAtHahnField.{u} @ExistsTowerOverField → ExistsTowerWithBound.{u}

theorem inductionStepHahn_of_backwardStability (hExistsAdjoinedElement : ExistsAdjoinedElementWithStartData.{u}) (hExistsStartOverField : ExistsStartOverField.{u}) (hOutputFromSmallerCorank : OutputAtStartDataFromSmallerCorank.{u}) (hBS : LaterGaussExtensionHasBallProperty.{u}) (hBk : BackwardStability.{u})
    (hTP : Desingularization.SemistableReduction.MixedCharHahnFields.ForallHahnEmbeddingOfInfiniteTranscendence.{u} fun _ _ gr κ _ _ _ _ _ => ExistsTowerAndPushedValuation gr.Eb κ)
    (hExistsInductionDatum : IsTrueAtHahnField.{u} @ExistsInductionDatumAtPushedValuation) (hLM : IsTrueAtHahnField.{u} @InductionCallAtPushedValuation) (hOB : IsTrueAtHahnField.{u} @ConclusionsExceptAxesOfPullback) (hTA : IsTrueAtHahnField.{u} @RingAlphaBetaOfTightExpansion)
    (hBA : IsTrueAtHahnField.{u} @BallFormsOfPushedNonTightExpansion) (hTo : IsTrueAtHahnField.{u} @ExistsToricRefinementRingAlphaBeta) (hCK : IsTrueAtHahnField.{u} @PreservedByToricRefinementChain) (hFE : IsTrueAtHahnField.{u} @FamiliesExtendToGaussExtensions)
    (hAF : IsTrueAtHahnField.{u} @FormalFlowRadiusProperties) (hFlowExtendsToGauss : IsTrueAtHahnField.{u} @FlowExtendsToGaussExtension) (hTS : IsTrueAtHahnField.{u} @StableAtOfTorusComposite) (hTorusInvariantIsGauss : IsTrueAtHahnField.{u} @TorusInvariantValuationIsGauss) : InductionStepHahn.{u} := by
  intro kk _ _ gr _ κ _ _ _ _ _ p₀ _ _ hrk hH c hrec p _ hp1 _ _ _ hB K₀ j T hE hAI hMonomialLocalUniformization hV hF hcor N a hN ha n St M hM htr g hg A hA Ψ hΨ
  have hS : StabilizingGaussExtensionCorankSucc.InductionDatumHypotheses K₀ T a := ⟨hE, hAI, hMonomialLocalUniformization, hV, hF, hN, ha⟩
  have hC : StabilizingGaussExtensionCorankSucc.InductionCallHypotheses K₀ T a M g A Ψ := ⟨hM, htr, hg, hA, hΨ⟩
  obtain ⟨u₀, St', t₀, j₀, ⟨sd⟩, hS', hcor', M', A', Ψ', hC', hback⟩ :=
    hExistsAdjoinedElement hExistsStartOverField kk gr κ p₀ hrk hH (hFE kk gr κ p₀ hrk hH) (hFlowExtendsToGauss kk gr κ p₀ hrk hH) (hAF kk gr κ p₀ hrk hH) (hTorusInvariantIsGauss kk gr κ p₀ hrk hH)
      (hTS kk gr κ p₀ hrk hH) p hp1 hB K₀ j T N a n St hS (by omega) M g A Ψ hC
  exact hback (hOutputFromSmallerCorank hBS hBk kk gr κ p₀ hrk hH (hTP kk gr κ p₀ hrk hH) (hExistsInductionDatum kk gr κ p₀ hrk hH) (hLM kk gr κ p₀ hrk hH)
    (hOB kk gr κ p₀ hrk hH) (hTA kk gr κ p₀ hrk hH) (hBA kk gr κ p₀ hrk hH) (hTo kk gr κ p₀ hrk hH) (hCK kk gr κ p₀ hrk hH)
    (hFlowExtendsToGauss kk gr κ p₀ hrk hH) (hAF kk gr κ p₀ hrk hH) (hTorusInvariantIsGauss kk gr κ p₀ hrk hH) c hrec p hp1 hB K₀ (j + 1) _ N a (n + 2) St' t₀ j₀ sd hS'
    (hcor'.trans hcor) M' g A' Ψ' hC')

theorem inductionBaseHahn_of_corankZeroCase (hG : IsTrueAtHahnField.{u} @InductionBaseOfFlowRadiusProperties) (hAF : IsTrueAtHahnField.{u} @FormalFlowRadiusProperties) (hSA : IsTrueAtHahnField.{u} @FlowCoeffsIntegralOfStable) (hUnitFlowCoeff : IsTrueAtHahnField.{u} @HasUnitFlowCoeffOfMonomialWitness)
    (hL : IsTrueAtHahnField.{u} fun k Ω _ _ _ _ => ExistsStableToricRefinement k Ω (normValuation Ω)) (hStabilityProperties : IsTrueAtHahnField.{u} @StabilityProperties) (hTorusInvariantIsGauss : IsTrueAtHahnField.{u} @TorusInvariantValuationIsGauss)
    (hTc : IsTrueAtHahnField.{u} fun k Ω _ _ _ _ => ∀ [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω], IsLargeExtension k Ω → Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.ExistsToricRefinement k Ω (normValuation Ω)) : InductionBaseHahn.{u} := by
  intro kk _ _ gr _ κ _ _ _ _ _ p _ _ hrk hH
  exact hG kk gr κ p hrk hH (hAF kk gr κ p hrk hH) (hSA kk gr κ p hrk hH) (hUnitFlowCoeff kk gr κ p hrk hH) (hL kk gr κ p hrk hH)
    (hStabilityProperties kk gr κ p hrk hH) (hTorusInvariantIsGauss kk gr κ p hrk hH) (hTc kk gr κ p hrk hH)

def IsTrueAtHahnTowers (P : ∀ {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
    {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} (X : ChartTower p K a FF ℓA) (_ : PushedValuationData X), Prop) : Prop :=
  Desingularization.SemistableReduction.MixedCharHahnFields.ForallHahnEmbeddingOfInfiniteTranscendence.{u} fun _ _ gr κ _ _ _ _ p => ∀ (K : IntermediateField gr.Eb (OfResidueField κ)) (N : ℕ) (a : Fin N → OfResidueField κ)
    (n : ℕ) (FF : Fin n → ParameterFamily K a) (nA : ℕ) (ℓA : Fin nA → EntireLetter gr.Eb (restrictValuation (normValuation _) K) (OfResidueField κ) 1)
    (X : ChartTower p K a FF ℓA) (Y : PushedValuationData X), IsRankOneValuedFunctionField gr.Eb (restrictValuation (normValuation _) K) → IsGaussTuple (normValuation _) K.val a 1 → P X Y

def DescentFromTowerProperties : Prop := IsTrueAtHahnTowers.{u} (fun X Y => BallDynamics.ExistsDynamics (X := X) (Y := Y)) → IsTrueAtHahnTowers.{u} (fun X Y => BallDynamics.ExistsSpecializationWithCharts (X := X) (Y := Y)) →
  IsTrueAtHahnTowers.{u} (fun X Y => BackwardStability.ExistsToricRefinementStable (X := X) (Y := Y)) → IsTrueAtHahnTowers.{u} (fun X Y => BallDynamics.ExistsMonomialChartOverGaussExtension (X := X) (Y := Y)) →
  IsTrueAtHahnField.{u} @ChartPointsExtendToHenselization → IsTrueAtHahnField.{u} @PointsExtendToToricRefinement → IsTrueAtHahnField.{u} @StabilityProperties → IsTrueAtHahnField.{u} @ExistsProductChart → BackwardStability.{u}

def DescentSpecializationFromHenselianity : Prop := IsTrueAtHahnField.{u} @HenselianFunctionValuesMemHenselization → IsTrueAtHahnField.{u} (fun k Ω _ _ _ _ => ChartHenselizationIsLocalIdempotent k Ω (normValuation Ω)) →
  IsTrueAtHahnTowers.{u} (fun X Y => BallDynamics.Specialization.ExistsSpecialization (X := X) (Y := Y)) → IsTrueAtHahnTowers.{u} (fun X Y => BallDynamics.Specialization.ExistsNormPreservingSpecialization (X := X) (Y := Y)) →
  IsTrueAtHahnTowers.{u} (fun X Y => BallDynamics.Specialization.ExistsChartAtCenterOfImage (X := X) (Y := Y)) → IsTrueAtHahnTowers.{u} (fun X Y => BallDynamics.Specialization.DomainEqUnitBallOfHenselization (X := X) (Y := Y)) →
  IsTrueAtHahnTowers.{u} (fun X Y => BallDynamics.ExistsSpecializationWithCharts (X := X) (Y := Y))

theorem backwardStability_of_descent (gB : DescentFromTowerProperties.{u}) (gS : DescentSpecializationFromHenselianity.{u}) (hD : IsTrueAtHahnTowers.{u} (fun X Y => BallDynamics.ExistsDynamics (X := X) (Y := Y)))
    (hT : IsTrueAtHahnTowers.{u} (fun X Y => BackwardStability.ExistsToricRefinementStable (X := X) (Y := Y))) (hC2 : IsTrueAtHahnTowers.{u} (fun X Y => BallDynamics.ExistsMonomialChartOverGaussExtension (X := X) (Y := Y)))
    (hTh : IsTrueAtHahnTowers.{u} (fun X Y => BallDynamics.Specialization.ExistsSpecialization (X := X) (Y := Y))) (hGd : IsTrueAtHahnTowers.{u} (fun X Y => BallDynamics.Specialization.ExistsNormPreservingSpecialization (X := X) (Y := Y)))
    (hMC : IsTrueAtHahnTowers.{u} (fun X Y => BallDynamics.Specialization.ExistsChartAtCenterOfImage (X := X) (Y := Y))) (hMB : IsTrueAtHahnTowers.{u} (fun X Y => BallDynamics.Specialization.DomainEqUnitBallOfHenselization (X := X) (Y := Y)))
    (hHenselValuesHahn : IsTrueAtHahnField.{u} @HenselianFunctionValuesMemHenselization) (hLF : IsTrueAtHahnField.{u} (fun k Ω _ _ _ _ => ChartHenselizationIsLocalIdempotent k Ω (normValuation Ω))) (hChartPointsExtend : IsTrueAtHahnField.{u} @ChartPointsExtendToHenselization)
    (hTP : IsTrueAtHahnField.{u} @PointsExtendToToricRefinement) (hStabilityProperties : IsTrueAtHahnField.{u} @StabilityProperties) (hP1 : IsTrueAtHahnField.{u} @ExistsProductChart) : BackwardStability.{u} :=
  gB hD (gS hHenselValuesHahn hLF hTh hGd hMC hMB) hT hC2 hChartPointsExtend hTP hStabilityProperties hP1

theorem inductionBaseAtHahnField_and_inductionStepAtHahnField
    (hTh : Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ExistsEquivariantMultiLetter.{u}) (hExistsStartOverField : ExistsStartOverField.{u}) (hFE : IsTrueAtHahnField.{u} @FamiliesExtendToGaussExtensions)
    (hBk : BackwardStability.{u}) (hPQ : ExistsGenericPreEmbedding.{u}) (hPF : ExistsPushedFamilies.{u}) (hJB : JacobianBound.{u}) (hBQ : BallLemmaAcrossValuations.{u})
    (hE1 : IsTrueAtHahnField.{u} @ExistsChartExpNegEpsEqOne) (hFlowExtendsToGauss : IsTrueAtHahnField.{u} @FlowExtendsToGaussExtension) (hAT : IsTrueAtHahnField.{u} @FlowTransportsAlongEmbedding) (hAL : IsTrueAtHahnField.{u} @FlowFamilyIsEntireLetter)
    (hAP : IsTrueAtHahnField.{u} @FlowLetterExtensionEvalSeries) (hRB : IsTrueAtHahnField.{u} @FlowRingFormIffBallForm) (hToricRefinementForms : IsTrueAtHahnField.{u} @FlowRingFormsOfToricRefinement)
    (hUnitFlowCoeff : IsTrueAtHahnField.{u} @HasUnitFlowCoeffOfMonomialWitness) (hSA : IsTrueAtHahnField.{u} @FlowCoeffsIntegralOfStable)
    (hL : IsTrueAtHahnField.{u} fun k Ω _ _ _ _ => ExistsStableToricRefinement k Ω (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (hStabilityProperties : IsTrueAtHahnField.{u} @StabilityProperties) (hTorusInvariantIsGauss : IsTrueAtHahnField.{u} @TorusInvariantValuationIsGauss)
    (hTS : IsTrueAtHahnField.{u} @StableAtOfTorusComposite) (hTP : IsTrueAtHahnField.{u} @PointsExtendToToricRefinement)
    (hTc : IsTrueAtHahnField.{u} fun k Ω _ _ _ _ => ∀ [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω], IsLargeExtension k Ω → Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.ExistsToricRefinement k Ω (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))
    (hTK : IsTrueAtHahnField.{u} @ExistsTowerOverField) (hLM : IsTrueAtHahnField.{u} @InductionCallAtPushedValuation) (hEU : IsTrueAtHahnField.{u} @UniformizerTorusExists)
    (hFormalFlowRadius : IsTrueAtHahnField.{u} @FormalFlowRadiusPropertiesOfExistsChartExpNegEpsEqOne) (gB : IsTrueAtHahnField.{u} @InductionBaseOfFlowRadiusProperties) (hExistsAdjoinedStartData : ExistsAdjoinedElementWithStartData.{u}) (hOutputFromSmallerCorank' : OutputAtStartDataFromSmallerCorank.{u})
    (hExistsTowerPushedValuation : ExistsTowerAndPushedValuationFromLetters.{u}) (hTowerFromThetaOutput : TowerExistsFromThetaOutput.{u}) (hExistsPushedEmbedding : ExistsPushedEmbeddingOfGenericPreEmbedding.{u}) (hBallReductionJacobian : BallReductionFromJacobianBound.{u}) (hOutputDescent : IsTrueAtHahnField.{u} @OutputDescentOfFamilyExtension)
    (hTightCoordinateLines : IsTrueAtHahnField.{u} @TightCoordinateLinesOfStability) (hLetterShiftBridges : IsTrueAtHahnField.{u} @BallMoveTransferOfFlowLetterExtensionEvalSeries) (hBallShiftOfBridges : IsTrueAtHahnField.{u} @BallFormsOfBallMoveTransferAndRingFormIffBallForm) (hToricEverywhere : IsTrueAtHahnField.{u} @ToricEverywhereOfToricRing)
    (hChainCondition : IsTrueAtHahnField.{u} @ChainConditionOfStableToricRing) (hEtaOnBase : IsTrueAtHahnField.{u} @EtaOnBaseOfToricUnits) (hEtaOnCoordinateLines : IsTrueAtHahnField.{u} @EtaOnCoordinateLinesOfExtension) (hEtaOfBaseAndLines : IsTrueAtHahnField.{u} @EtaOfBaseAndCoordinateLines) :
    Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation.InductionBaseHahn.{u} ∧ Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation.InductionStepHahn.{u} := by
  have hAF : IsTrueAtHahnField.{u} @FormalFlowRadiusProperties := by
    intro kk _ _ gr _ κ _ _ _ _ _ p _ _ hrk hH
    exact hFormalFlowRadius kk gr κ p hrk hH (hE1 kk gr κ p hrk hH)
  have hExistsInductionDatum : IsTrueAtHahnField.{u} @ExistsInductionDatumAtPushedValuation := by
    intro kk _ _ gr _ κ _ _ _ _ _ p _ _ hrk hH
    exact hEtaOfBaseAndLines kk gr κ p hrk hH (hEtaOnBase kk gr κ p hrk hH (hTorusInvariantIsGauss kk gr κ p hrk hH)) (hEU kk gr κ p hrk hH)
      (hEtaOnCoordinateLines kk gr κ p hrk hH (hFlowExtendsToGauss kk gr κ p hrk hH) (hAT kk gr κ p hrk hH) (hAF kk gr κ p hrk hH))
      (hFE kk gr κ p hrk hH) (hFlowExtendsToGauss kk gr κ p hrk hH) (hAF kk gr κ p hrk hH)
  have hOB : IsTrueAtHahnField.{u} @ConclusionsExceptAxesOfPullback := by
    intro kk _ _ gr _ κ _ _ _ _ _ p _ _ hrk hH
    exact hOutputDescent kk gr κ p hrk hH (hFE kk gr κ p hrk hH) (hStabilityProperties kk gr κ p hrk hH)
  have hTA : IsTrueAtHahnField.{u} @RingAlphaBetaOfTightExpansion := by
    intro kk _ _ gr _ κ _ _ _ _ _ p _ _ hrk hH
    exact hTightCoordinateLines kk gr κ p hrk hH (hFlowExtendsToGauss kk gr κ p hrk hH) (hAF kk gr κ p hrk hH) (hSA kk gr κ p hrk hH) (hUnitFlowCoeff kk gr κ p hrk hH)
  have hBA : IsTrueAtHahnField.{u} @BallFormsOfPushedNonTightExpansion := by
    intro kk _ _ gr _ κ _ _ _ _ _ p _ _ hrk hH
    exact hBallShiftOfBridges kk gr κ p hrk hH (hLetterShiftBridges kk gr κ p hrk hH (hAP kk gr κ p hrk hH)).1
      (hLetterShiftBridges kk gr κ p hrk hH (hAP kk gr κ p hrk hH)).2 (hRB kk gr κ p hrk hH)
  have hTo : IsTrueAtHahnField.{u} @ExistsToricRefinementRingAlphaBeta := by
    intro kk _ _ gr _ κ _ _ _ _ _ p _ _ hrk hH
    exact hToricEverywhere kk gr κ p hrk hH (hRB kk gr κ p hrk hH) (hToricRefinementForms kk gr κ p hrk hH) (hTP kk gr κ p hrk hH)
  have hCK : IsTrueAtHahnField.{u} @PreservedByToricRefinementChain := by
    intro kk _ _ gr _ κ _ _ _ _ _ p _ _ hrk hH
    exact hChainCondition kk gr κ p hrk hH (hStabilityProperties kk gr κ p hrk hH) (hToricRefinementForms kk gr κ p hrk hH)
  have hTPd : Desingularization.SemistableReduction.MixedCharHahnFields.ForallHahnEmbeddingOfInfiniteTranscendence.{u} fun _ _ gr κ _ _ _ _ _ => ExistsTowerAndPushedValuation gr.Eb κ := by
    intro kk _ _ gr _ κ _ _ _ _ _ p _ _ hrk hH
    exact hExistsTowerPushedValuation (hTowerFromThetaOutput hTh hTK) (hExistsPushedEmbedding hTorusInvariantIsGauss hPQ hPF) kk gr κ p hrk hH (hAL kk gr κ p hrk hH) (hAF kk gr κ p hrk hH)
      (hTorusInvariantIsGauss kk gr κ p hrk hH)
  exact ⟨inductionBaseHahn_of_corankZeroCase gB hAF hSA hUnitFlowCoeff hL hStabilityProperties hTorusInvariantIsGauss hTc,
    inductionStepHahn_of_backwardStability hExistsAdjoinedStartData hExistsStartOverField hOutputFromSmallerCorank' (hBallReductionJacobian hJB hBQ) hBk hTPd hExistsInductionDatum hLM hOB hTA hBA hTo hCK hFE hAF hFlowExtendsToGauss hTS hTorusInvariantIsGauss⟩

end Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation.HahnFieldInduction
