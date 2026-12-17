import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.GaussExtensionsAndInvariantCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]
def ChartDescentWithRegularRadii (n : ℕ) : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {j : ℕ} (K₀ : IntermediateField k K) (χ : Fin j → K) (η : SeminormPoint vk K) (A R₀ : Subalgebra vk.integer K)
  (P : List (LocalPresentation vk K)), TorusInvariantSetup K₀ χ η A R₀ P → Algebra.trdeg k K₀ ≤ n →
  ∀ (K' : Type u) [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (v : K') (c : ℝ) (η' : SeminormPoint vk K') (C' : FramedSemistableRing η'),
  IsPurelyTranscendentalBy i ![v] → 0 < c → c < 1 → IsGaussExtension i ![v] ![c] η η' → C'.IsChart →
  C'.HasMonomialDenominators (Algebra.adjoin vk.integer (i '' (A : Set K) ∪ {v})) → C'.IsMonomial v → (∃ f ∈ A, η.v f < 1 ∧ C'.IsMonomial (i f)) →
  (∀ p ∈ P, i p.T ∈ C'.R) → (∀ p ∈ P, (∃ τ' : PowerSeriesHom vk K' (Fin p.N), IsExtensionFixing i ![v] p.τ τ' ∧ C'.PreservesCoordinates τ') ∧
    ∃ S, IsFamilyAt η R₀ S p ∧ ∀ f ∈ A, ∃ b ∈ S, C'.IsMonomial (i b) ∧ f * b ∈ S) →
  (∃ τ' : PowerSeriesHom vk K' Unit, (∀ f, τ' (i f) = MvPowerSeries.C (i f)) ∧ τ' v = MvPowerSeries.C v * (1 + X ()) ∧ C'.PreservesCoordinates τ') →
  ∃ C : FramedSemistableRing η, C.IsChart ∧ C.HasMonomialDenominators A ∧ (∀ f, (i f ∈ C'.R → f ∈ C.R) ∧ (C'.IsMonomial (i f) → C.IsMonomial f)) ∧ ∀ p ∈ P, C.PreservesCoordinates p.τ
def ScaledMapsCoeffsIntoOfDenominatorDividingPow : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} (τ : PowerSeriesHom vk K σ) (R B R₁ : Subalgebra vk.integer K) (p j : K) (N : ℕ) (T : Set K), IsDeformationMap τ →
  MapsCoeffsInto τ R → p ∈ R → j ∈ R → j ≠ 0 → p ^ N / j ∈ R₁ → T.Finite → (∀ g ∈ T, ∃ n : ℕ, j ^ n * g ∈ R) →
  B = Algebra.adjoin vk.integer ((R : Set K) ∪ T) → IsLocalizationOf B R₁ → ∃ M₀ : ℕ, ∀ M ≥ M₀, MapsCoeffsInto (rescaleBy (fun _ => p ^ M) τ) R₁
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
