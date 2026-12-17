import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ThetaCompatibility
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.TowerOverFieldDefs
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.WordsConditionDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.ChartDescent
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.AdmissibleBaseHenselization
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.HenselizationImmediate
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.ConjugateInvariantSeparable
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.ConjugateInvariantHenselization
noncomputable section

open MvPolynomial
open IntermediateField
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation.TowerData

open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart hiding ExistsTowerData
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

def ExistsTowerData : Prop := ∀ {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  (p : ℕ) [Fact p.Prime] (hp1 : normValuation Ω (p : Ω) < 1) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω],
  IsLargeExtension k Ω → Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.DivisorOfMonomialIsMonomial k Ω (normValuation Ω) → MemLocalHenselizationEventually k Ω → DenseValueGroupOfPositiveCorank k Ω → ∀ (K : IntermediateField k Ω), IsRankOneValuedFunctionField k (restrictValuation (normValuation Ω) K) → HasMonomialLocalUniformization (normValuation Ω) K →
  IsFull (normValuation Ω) K → HasPositiveCorank (normValuation Ω) K → ∀ (N : ℕ) (a : Fin N → Ω), IsGaussTuple (normValuation Ω) K.val a 1 →
  ∀ (n : ℕ) (FF : Fin n → ParameterFamily K a) (nA : ℕ) (ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1),
  (∀ l, ∃ t j, IsLetterOfFamily (FF t) j (ℓA l)) → ∀ (e : ℕ) (Θ Θi : EntireLetter k (restrictValuation (normValuation Ω) K) Ω e)
  (TH : ThetaPushProperties k Ω p K a FF Θ Θi) (Lt : AdjoinedLetters K a FF ℓA Θ Θi) (S : ProductAtlas K a),
  ∀ (A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω), IsAffineModel (normValuation Ω) K A → ∀ S₁ : Finset Ω, (∀ ψ ∈ S₁, ψ ∈ K ∧ ψ ≠ 0) → ∀ θ₀ : ℝ≥0, θ₀ < 1 →
  ∃ D : TowerData S TH Lt, (S.eA (D.j 0)).HasMonomialDenominatorsOver A ∧ (∀ ψ ∈ S₁, (S.eA (D.j 0)).IsAdaptedMonomial ψ) ∧ θ₀ < D.θ ∧
    D.θ < (S.eA (D.j 0)).expNegEps ^ 4

end Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation.TowerData
