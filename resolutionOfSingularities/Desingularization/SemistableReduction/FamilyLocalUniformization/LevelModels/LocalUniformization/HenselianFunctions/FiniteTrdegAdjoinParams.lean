import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.ConjugateOverGenericPoint
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussTupleIsometry
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.GaussTupleOfGenericParameter
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.TowerLevels
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GroupLawEmbeddings
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.TranscendenceDegree
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
namespace GenericPush
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA} {Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X}

theorem trdeg_adjoinParams_gaussVar_finite (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) : Algebra.trdeg k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b) < Cardinal.aleph0 := by
  have h1 := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EventuallyOnCharts.trdeg_finite_of_chart X.C₁
  have h2 := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CastChart.trdeg_adjoinParams_lt_of_trdeg_lt h1 ![Y.u]
  exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CastChart.trdeg_adjoinParams_lt_of_trdeg_lt h2 Z.b

theorem trdeg_adjoinParams_range_finite (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) : Algebra.trdeg k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams Z.Qb.fieldRange a) < Cardinal.aleph0 := by
  have hF : Algebra.trdeg k Z.Qb.fieldRange < Cardinal.aleph0 := by
    rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.JacobianBound.trdeg_fieldRange]
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.trdeg_adjoinParams_gaussVar_finite Z
  exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CastChart.trdeg_adjoinParams_lt_of_trdeg_lt hF a

theorem genericPushPreservesOverEtaOne_of_exists_isometry [CompleteSpace Ω] [IsAlgClosed Ω] (hB : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsLargeExtension k Ω) (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y)
    (hIsGaussTuple : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b).val a 1) (hGQ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) Z.Qb.fieldRange.val a 1)
    (hGc : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams Z.Qb.fieldRange a).val Y.c 1)
    (hg : ∃ g : Ω ≃ₐ[k] Ω, (∀ y, ‖g y‖ = ‖y‖) ∧ (∀ f ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams Y.Q.fieldRange (Fin.append a Y.c), g f = Y.Θp.g f) ∧
      (∀ i, g (Z.b i) = Z.b i) ∧ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsStable Z.R₁ (Fin.append a Y.c) g) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.GenericPushPreservesOverEtaOne Z := by
  intro Q c hQ hgen
  obtain ⟨j, hj, hja, ho⟩ := hQ
  obtain ⟨g, hgi, hgΘ, hgb, -⟩ := hg
  set L₁ := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams Z.Qb.fieldRange a
  have hσ : ∀ z : L₁, ‖((j : Ω →ₐ[k] Ω).comp L₁.val) z‖ = ‖(z : Ω)‖ := fun z => hj _
  have hx' := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.isGaussTuple_extensionEmbedding_of_isGenericParameter hB Z Q j hj hja ho c hgen
  obtain ⟨ι, hι, hιL, hιc⟩ := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.exists_isometry_extending_isGaussTuple hB (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.trdeg_adjoinParams_range_finite Z) _ hσ Y.c (fun i => c i * Q.2 0) hGc hx'
  have hιF : ∀ z ∈ Z.Qb.fieldRange, ι z = j z := fun z hz =>
    hιL ⟨z, (le_sup_left : Z.Qb.fieldRange ≤ L₁) hz⟩
  have hιa : ∀ i, ι (a i) = a i := fun i => by
    rw [hιL ⟨a i, (le_sup_right : _ ≤ L₁) (IntermediateField.subset_adjoin k _ ⟨i, rfl⟩)⟩]
    exact hja i
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.isConjugateOverGenericPoint_theta_of_isometry hB Z hIsGaussTuple hGQ g hgi hgΘ hgb Q j hj hja ho c (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.mem_closedBallSubgroup_of_isGenericParameter Z Q c hgen) ι hι hιF hιa hιc

end
end GenericPush
end BallDynamics
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
