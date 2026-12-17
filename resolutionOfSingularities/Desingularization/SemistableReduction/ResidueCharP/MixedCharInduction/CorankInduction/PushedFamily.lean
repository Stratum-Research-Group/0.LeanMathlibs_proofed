import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.PushedEmbeddings
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.StabilityProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.IsometricAlgEquivExtension
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.FramedRing
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.ChartLifting.EmbeddedLocalUniformizationDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.StartingFamily
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HahnEmbeddings.UniversalHahnDomain
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.BackwardStabilityDefs
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.PushedEmbeddingDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.ChartDescent
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.MoveSystem
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.EntireAdditiveLetter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GradedClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.Move
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ConstantCoefficient
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.Twist
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LeastMissingCoefficient
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace PushedFamily
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
section
variable {kk : Type u} [Field kk] {gr : Desingularization.SemistableReduction.LevelIdeals.RankOneBase kk} {κ : Type u} [Field κ] [TeichmullerSeries.Parameters κ] [Algebra kk κ] [Algebra gr.Eb (OfResidueField κ)]

structure PushHypotheses {p : ℕ} (K₀ : IntermediateField gr.Eb (OfResidueField κ)) {j : ℕ} (T : Fin j → OfResidueField κ) {N n nA : ℕ}
    (a : Fin N → OfResidueField κ) (FF : Fin n → ParameterFamily (adjoinParams K₀ T) a)
    (ℓA : Fin nA → EntireLetter gr.Eb (restrictValuation (normValuation _) (adjoinParams K₀ T)) (OfResidueField κ) 1) (X : ChartTower p (adjoinParams K₀ T) a FF ℓA) (Y : PushedEmbedding X) : Prop where
  inf : ¬ (AlgebraicIndependent.matroid kk κ).IsRkFinite Set.univ
  hahn : Desingularization.SemistableReduction.MixedCharHahnFields.IsCompatibleHahnEmbedding gr κ
  ess : Algebra.EssFiniteType gr.Eb K₀
  ai : AlgebraicIndependent K₀ T
  elu : HasMonomialLocalUniformizationEverywhere (normValuation _) K₀
  vff : IsRankOneValuedFunctionField gr.Eb (restrictValuation (normValuation _) (adjoinParams K₀ T))
  full : IsFull (normValuation _) (adjoinParams K₀ T)
  ga : IsGaussTuple (normValuation _) (adjoinParams K₀ T).val a 1
  tor : ∀ i, ∃ t, (FF t).IsTorusAction K₀ T i
  e_pos : 1 ≤ X.e
  cap : HasGroupLawApproximation X
  preserves_center_lowers_corank : PreservesCenterAndLowersCorank Y
  moves_points_over_valuation : MovesPointsOverValuation Y

variable {p : ℕ} {K₀ : IntermediateField gr.Eb (OfResidueField κ)} {j : ℕ} {T : Fin j → OfResidueField κ} {N n nA : ℕ}
  {a : Fin N → OfResidueField κ} {FF : Fin n → ParameterFamily (adjoinParams K₀ T) a}
  {ℓA : Fin nA → EntireLetter gr.Eb (restrictValuation (normValuation _) (adjoinParams K₀ T)) (OfResidueField κ) 1} {X : ChartTower p (adjoinParams K₀ T) a FF ℓA}

def IsPushedFamily (Y : PushedEmbedding X) (t : Fin n) (Φ₁ : ParameterFamily Y.Q.fieldRange (Fin.append a Y.c)) : Prop :=
  Φ₁.g Y.u = Y.u ∧
  (∀ (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing gr.Eb (normValuation (OfResidueField κ))) (OfResidueField κ)), (S : Set (OfResidueField κ)) = localHenselization (normValuation _) (productChartRing X.C₂ a) → ∀ π, IsCentredPoint S X.C₂.x π →
    (∀ (f : adjoinParams (adjoinParams K₀ T) ![Y.u]) (f' : S), (f : OfResidueField κ) ∈ X.C₂.R → (f : OfResidueField κ) = f' → π f' = Y.Q f) →
    (∀ i (f' : S), (f' : OfResidueField κ) = a i → π f' = a i) →
    ∀ (f : adjoinParams (adjoinParams K₀ T) ![Y.u]), (f : OfResidueField κ) ∈ X.C₁.R → ∀ f' : S,
      ((f' : OfResidueField κ) = (FF t).g f → Φ₁.g (Y.Q f) = π f') ∧ ((f' : OfResidueField κ) = (FF t).g.symm f → Φ₁.g.symm (Y.Q f) = π f')) ∧
  (∀ (Qa : adjoinParams (adjoinParams (adjoinParams K₀ T) ![Y.u]) a →ₐ[gr.Eb] OfResidueField κ),
    (∀ (f : adjoinParams (adjoinParams K₀ T) ![Y.u]) (f' : adjoinParams (adjoinParams (adjoinParams K₀ T) ![Y.u]) a), (f : OfResidueField κ) = f' → Qa f' = Y.Q f) →
    (∀ i (f' : adjoinParams (adjoinParams (adjoinParams K₀ T) ![Y.u]) a), (f' : OfResidueField κ) = a i → Qa f' = a i) →
    ∀ (f : adjoinParams (adjoinParams K₀ T) ![Y.u]) (h : adjoinParams (adjoinParams (adjoinParams K₀ T) ![Y.u]) a), (f : OfResidueField κ) ∈ adjoinParams K₀ T →
      (FF t).g f = h → Φ₁.g (Y.Q f) = Qa h) ∧
  Φ₁.HasGroupLaw

def IsThetaPlus (Y : PushedEmbedding X) (Θp : ParameterFamily Y.Q.fieldRange (Fin.append a Y.c)) : Prop :=
  Θp.g Y.u = Y.u ∧
  (∀ (π : chartSubring X.C₂ →+* OfResidueField κ), (∀ (b : chartSubring X.C₂) (f : adjoinParams (adjoinParams K₀ T) ![Y.u]), (f : OfResidueField κ) = ((b : adjoinParams K₀ T) : OfResidueField κ) → π b = Y.Q f) →
    ∀ (b : chartSubring X.C₁) (f : adjoinParams (adjoinParams K₀ T) ![Y.u]), (f : OfResidueField κ) = ((b : adjoinParams K₀ T) : OfResidueField κ) →
      Θp.g (Y.Q f) = X.T₂ true (evalPoint π fun i => π X.ν₂ * (Y.c i / Y.u)) b ∧
      Θp.g.symm (Y.Q f) = X.T₂ false (evalPoint π fun i => π X.ν₂ * (Y.c i / Y.u)) b) ∧
  Θp.HasGroupLaw

def IsTorusOfParameter (Y : PushedEmbedding X) (τ : ParameterFamily Y.Q.fieldRange (Fin.append a Y.c)) : Prop :=
  ((∀ f : adjoinParams (adjoinParams K₀ T) ![Y.u], (f : OfResidueField κ) ∈ adjoinParams K₀ T → τ.g (Y.Q f) = Y.Q f) ∧
    ∃ l, τ.g Y.u = Y.u * (1 + Fin.append a Y.c l)) ∧ τ.HasGroupLaw

end
end PushedFamily
end Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
