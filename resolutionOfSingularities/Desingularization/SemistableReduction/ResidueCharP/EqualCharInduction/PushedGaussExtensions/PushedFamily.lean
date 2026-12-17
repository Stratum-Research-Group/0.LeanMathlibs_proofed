import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.PushedEmbeddings
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.StabilityProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.IsometricAlgEquivExtension
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.FramedRing
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.ChartLifting.EmbeddedLocalUniformizationDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.StartingFamily
import Desingularization.SemistableReduction.ResidueCharP.EqualCharAmbientFields.CharPOpenGround
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.HahnFields.StandingHypotheses
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.BackwardStabilityDefs
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.PushedEmbeddingDefs
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace PushedFamily
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
section
variable {kk : Type u} [Field kk] {gr : Desingularization.SemistableReduction.LevelIdeals.RankOneBase kk} [Desingularization.SemistableReduction.EqualCharHahnFields.GroundWithCoefficientField gr] {κ : Type u} [Field κ] [Algebra kk κ] [Algebra gr.Eb (AbsorbingWords.RealHahnSeriesField κ)]

structure PushedFamilyHypotheses {p : ℕ} (K₀ : IntermediateField gr.Eb (AbsorbingWords.RealHahnSeriesField κ)) {j : ℕ} (T : Fin j → AbsorbingWords.RealHahnSeriesField κ) {N n nA : ℕ}
    (a : Fin N → AbsorbingWords.RealHahnSeriesField κ) (FF : Fin n → ParameterFamily (adjoinParams K₀ T) a)
    (ℓA : Fin nA → EntireLetter gr.Eb (restrictValuation (normValuation _) (adjoinParams K₀ T)) (AbsorbingWords.RealHahnSeriesField κ) 1) (X : ChartTower p (adjoinParams K₀ T) a FF ℓA) (Y : PushedEmbedding X) : Prop where
  inf : ¬ (AlgebraicIndependent.matroid kk κ).IsRkFinite Set.univ
  hahn : Desingularization.SemistableReduction.EqualCharHahnFields.IsCompatibleHahnEmbedding gr κ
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

variable {p : ℕ} {K₀ : IntermediateField gr.Eb (AbsorbingWords.RealHahnSeriesField κ)} {j : ℕ} {T : Fin j → AbsorbingWords.RealHahnSeriesField κ} {N n nA : ℕ}
  {a : Fin N → AbsorbingWords.RealHahnSeriesField κ} {FF : Fin n → ParameterFamily (adjoinParams K₀ T) a}
  {ℓA : Fin nA → EntireLetter gr.Eb (restrictValuation (normValuation _) (adjoinParams K₀ T)) (AbsorbingWords.RealHahnSeriesField κ) 1} {X : ChartTower p (adjoinParams K₀ T) a FF ℓA}

def IsPushedFamily (Y : PushedEmbedding X) (t : Fin n) (Φ₁ : ParameterFamily Y.Q.fieldRange (Fin.append a Y.c)) : Prop :=
  Φ₁.g Y.u = Y.u ∧
  (∀ (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing gr.Eb (normValuation (AbsorbingWords.RealHahnSeriesField κ))) (AbsorbingWords.RealHahnSeriesField κ)), (S : Set (AbsorbingWords.RealHahnSeriesField κ)) = localHenselization (normValuation _) (productChartRing X.C₂ a) → ∀ π, IsCentredPoint S X.C₂.x π →
    (∀ (f : adjoinParams (adjoinParams K₀ T) ![Y.u]) (f' : S), (f : AbsorbingWords.RealHahnSeriesField κ) ∈ X.C₂.R → (f : AbsorbingWords.RealHahnSeriesField κ) = f' → π f' = Y.Q f) →
    (∀ i (f' : S), (f' : AbsorbingWords.RealHahnSeriesField κ) = a i → π f' = a i) →
    ∀ (f : adjoinParams (adjoinParams K₀ T) ![Y.u]), (f : AbsorbingWords.RealHahnSeriesField κ) ∈ X.C₁.R → ∀ f' : S,
      ((f' : AbsorbingWords.RealHahnSeriesField κ) = (FF t).g f → Φ₁.g (Y.Q f) = π f') ∧ ((f' : AbsorbingWords.RealHahnSeriesField κ) = (FF t).g.symm f → Φ₁.g.symm (Y.Q f) = π f')) ∧
  (∀ (Qa : adjoinParams (adjoinParams (adjoinParams K₀ T) ![Y.u]) a →ₐ[gr.Eb] AbsorbingWords.RealHahnSeriesField κ),
    (∀ (f : adjoinParams (adjoinParams K₀ T) ![Y.u]) (f' : adjoinParams (adjoinParams (adjoinParams K₀ T) ![Y.u]) a), (f : AbsorbingWords.RealHahnSeriesField κ) = f' → Qa f' = Y.Q f) →
    (∀ i (f' : adjoinParams (adjoinParams (adjoinParams K₀ T) ![Y.u]) a), (f' : AbsorbingWords.RealHahnSeriesField κ) = a i → Qa f' = a i) →
    ∀ (f : adjoinParams (adjoinParams K₀ T) ![Y.u]) (h : adjoinParams (adjoinParams (adjoinParams K₀ T) ![Y.u]) a), (f : AbsorbingWords.RealHahnSeriesField κ) ∈ adjoinParams K₀ T →
      (FF t).g f = h → Φ₁.g (Y.Q f) = Qa h) ∧
  Φ₁.HasGroupLaw

def IsPushedTheta (Y : PushedEmbedding X) (Θp : ParameterFamily Y.Q.fieldRange (Fin.append a Y.c)) : Prop :=
  Θp.g Y.u = Y.u ∧
  (∀ (π : chartSubring X.C₂ →+* AbsorbingWords.RealHahnSeriesField κ), (∀ (b : chartSubring X.C₂) (f : adjoinParams (adjoinParams K₀ T) ![Y.u]), (f : AbsorbingWords.RealHahnSeriesField κ) = ((b : adjoinParams K₀ T) : AbsorbingWords.RealHahnSeriesField κ) → π b = Y.Q f) →
    ∀ (b : chartSubring X.C₁) (f : adjoinParams (adjoinParams K₀ T) ![Y.u]), (f : AbsorbingWords.RealHahnSeriesField κ) = ((b : adjoinParams K₀ T) : AbsorbingWords.RealHahnSeriesField κ) →
      Θp.g (Y.Q f) = X.T₂ true (evalPoint π fun i => π X.ν₂ * (Y.c i / Y.u)) b ∧
      Θp.g.symm (Y.Q f) = X.T₂ false (evalPoint π fun i => π X.ν₂ * (Y.c i / Y.u)) b) ∧
  Θp.HasGroupLaw

def IsPushedTorus (Y : PushedEmbedding X) (τ : ParameterFamily Y.Q.fieldRange (Fin.append a Y.c)) : Prop :=
  ((∀ f : adjoinParams (adjoinParams K₀ T) ![Y.u], (f : AbsorbingWords.RealHahnSeriesField κ) ∈ adjoinParams K₀ T → τ.g (Y.Q f) = Y.Q f) ∧
    ∃ l, τ.g Y.u = Y.u * (1 + Fin.append a Y.c l)) ∧ τ.HasGroupLaw

end
end PushedFamily
end Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily
