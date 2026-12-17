import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HahnSeriesFields.PullbackSecondExtensionFalse
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ExtensionEmbedding
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.SpecializationTimesUnit
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ExtensionEmbedding
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall

noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA} {Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X}

open Classical in
def extensionEmbeddingOrZero (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (γ : Ω) : Ω := if h : γ ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b then Z.Qb ⟨γ, h⟩ else 0

theorem extensionEmbeddingOrZero_eq (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b) : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ExtensionEmbedding.extensionEmbeddingOrZero Z f = Z.Qb f := by
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ExtensionEmbedding.extensionEmbeddingOrZero, dif_pos f.2]

theorem variables_mem_chart_ring (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (hIF : ∀ i, Z.R₁.IsGroundMaximalIdealMultiple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i)) (i : Fin (Z.m + 1)) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i ∈ Z.R₁.R :=
  Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushedChart.MemHenselizationPushedChart.isGroundMaximalIdealMultiple_mem_ring Z.R₁ (hIF i)

theorem extensionEmbedding_mem_of_mem_adjoin (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (G : Set Ω) (hG : G ⊆ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b) (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b)
    (hf : (f : Ω) ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) G) (T : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω) (hT : ∀ γ ∈ G, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ExtensionEmbedding.extensionEmbeddingOrZero Z γ ∈ T) : Z.Qb f ∈ T := by
  have hle : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) G ≤ (T.comap (Z.Qb.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)))).map
      ((Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b).val.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))) := by
    refine Algebra.adjoin_le fun x hx => ?_
    refine ⟨⟨x, hG hx⟩, ?_, rfl⟩
    show Z.Qb ⟨x, hG hx⟩ ∈ T
    rw [← Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ExtensionEmbedding.extensionEmbeddingOrZero_eq Z ⟨x, hG hx⟩]
    exact hT x hx
  obtain ⟨f', hf', e⟩ := hle hf
  have : f' = f := Subtype.ext e
  subst this
  exact hf'

theorem mem_adjoinParams_of_isAffineModel (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) {A₂ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω} (hA₂ : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.IsAffineModel (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K A₂) :
    ∀ γ ∈ A₂, γ ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b := fun γ hγ =>
  Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SecondChartPoints.base_le_adjoinParams_gaussVar Z ((hA₂.2.2 γ).2 ⟨γ, hγ, 1, one_mem _, by simp⟩)

theorem mem_thirdChart_ring_of_mem {A₂ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω} (hA₂R : (X.C₂.R : Set Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenter (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) A₂) :
    ∀ γ ∈ A₂, γ ∈ X.C₃.R := fun γ hγ => by
  have h2 : γ ∈ (X.C₂.R : Set Ω) := by
    rw [hA₂R]
    exact ⟨γ, hγ, 1, one_mem _, by simp, by simp⟩
  exact (X.h₃ true).le.1.1 h2

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ExtensionEmbedding
