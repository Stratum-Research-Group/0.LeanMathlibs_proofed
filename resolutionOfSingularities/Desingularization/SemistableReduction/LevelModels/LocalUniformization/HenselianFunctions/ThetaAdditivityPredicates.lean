import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.HahnEmbedding
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.CompatibleFamily
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.FramedRing
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.ChartLifting.EmbeddedLocalUniformizationDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.StartingFamily
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.PushedEmbeddings
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.StabilityProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.IsometricAlgEquivExtension
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace CompatibleFamilies

section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

noncomputable def thetaPushOnChart (X : ChartTower p K a FF ℓA) (b : Bool) (P : K →ₐ[k] Ω) (u : Ω) (x : Fin X.e → Ω) : chartSubring X.C₁ →+* Ω :=
  X.T₂ b (evalPoint (restrictPoint P (chartSubring X.C₂)) fun i => restrictPoint P (chartSubring X.C₂) X.ν₂ * (x i / u))

noncomputable def restrictedPoint (Y : PushedEmbedding X) : K →ₐ[k] Ω := Y.Q.comp (IntermediateField.inclusion le_sup_left)

def ThetaNearPushedPoint (Y : PushedEmbedding X) : Prop :=
  ∀ Q' : adjoinParams K ![Y.u] →ₐ[k] Ω, (∀ f, ‖Q' f‖ = ‖Y.Q f‖) →
    (∀ (b : chartSubring X.C₃) (f : adjoinParams K ![Y.u]), (f : Ω) = ((b : K) : Ω) →
      Q' f = X.T₄ (evalPoint (restrictPoint (((adjoinParams K ![Y.u]).val).comp (IntermediateField.inclusion le_sup_left)) (chartSubring X.C₄))
        fun i => (adjoinParams K ![Y.u]).val (IntermediateField.inclusion le_sup_left (X.ν₄ : K)) * ((Y.s' + Y.c) i / Y.u)) b) →
    ∃ θ : ℝ, θ < 1 ∧ ∀ b : chartSubring X.C₁,
      ‖thetaPushOnChart X true (restrictedPoint Y) Y.u Y.c b - Q'.comp (IntermediateField.inclusion le_sup_left) (b : K)‖ ≤
        θ * ‖Q'.comp (IntermediateField.inclusion le_sup_left) (b : K)‖

def ThetaAdditivity (Y : PushedEmbedding X) : Prop :=
  ∀ c' c'' : Fin X.e → Ω, IsGaussTuple (normValuation Ω) Y.Q.fieldRange.val (Fin.append c' c'') 1 →
    ∀ ϑ : K →ₐ[k] Ω, (∀ b : chartSubring X.C₁, ϑ b = thetaPushOnChart X true (restrictedPoint Y) Y.u c' b) →
    ∃ θ : ℝ, θ < 1 ∧ ∀ b : chartSubring X.C₁,
      ‖thetaPushOnChart X true ϑ Y.u c'' b - thetaPushOnChart X true (restrictedPoint Y) Y.u (c' + c'') b‖ ≤ θ * ‖thetaPushOnChart X true (restrictedPoint Y) Y.u (c' + c'') b‖
end

def ThetaNearPushedPointUnderHypotheses : Prop := Desingularization.SemistableReduction.LevelSubrings.ForallHahnGround.{u} fun _ _ gr κ _ _ _ p => ∀ (K₀ : IntermediateField gr.Eb (AbsorbingWords.RealHahnSeriesField κ)) (j : ℕ)
  (T : Fin j → AbsorbingWords.RealHahnSeriesField κ) (N n nA : ℕ) (a : Fin N → AbsorbingWords.RealHahnSeriesField κ) (FF : Fin n → ParameterFamily (adjoinParams K₀ T) a)
  (ℓA : Fin nA → EntireLetter gr.Eb (restrictValuation (normValuation _) (adjoinParams K₀ T)) (AbsorbingWords.RealHahnSeriesField κ) 1) (X : ChartTower p (adjoinParams K₀ T) a FF ℓA) (Y : PushedEmbedding X),
  StandingHypotheses K₀ T a FF ℓA X Y → ThetaNearPushedPoint Y

def ThetaAdditivityUnderHypotheses : Prop := Desingularization.SemistableReduction.LevelSubrings.ForallHahnGround.{u} fun _ _ gr κ _ _ _ p => ∀ (K₀ : IntermediateField gr.Eb (AbsorbingWords.RealHahnSeriesField κ)) (j : ℕ)
  (T : Fin j → AbsorbingWords.RealHahnSeriesField κ) (N n nA : ℕ) (a : Fin N → AbsorbingWords.RealHahnSeriesField κ) (FF : Fin n → ParameterFamily (adjoinParams K₀ T) a)
  (ℓA : Fin nA → EntireLetter gr.Eb (restrictValuation (normValuation _) (adjoinParams K₀ T)) (AbsorbingWords.RealHahnSeriesField κ) 1) (X : ChartTower p (adjoinParams K₀ T) a FF ℓA) (Y : PushedEmbedding X),
  StandingHypotheses K₀ T a FF ℓA X Y → ThetaAdditivity Y

end CompatibleFamilies
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
