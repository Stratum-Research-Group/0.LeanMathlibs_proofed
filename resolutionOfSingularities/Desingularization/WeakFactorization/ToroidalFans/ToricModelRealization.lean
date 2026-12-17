import Desingularization.WeakFactorization.ToricRealization.RegularityAndRays
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.NormalizedBlowupResolution.ChartIdealBoundsSupplement
import Desingularization.SemistableReduction.ComponentBlowups.ComponentDecompositionSupplement
import Desingularization.SemistableReduction.ComponentBlowups.ConductorSupplement
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationGeneratorsSupplement
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationIdealConditionsSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedStalkSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationFiniteSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalizationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.PrincipalBlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ProjectiveModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SectionsSubalgebraChartSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SpecSubalgebraMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraFractionFieldSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraLocalRingSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraSpecializationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ValuativeSeparatednessSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.DvrNonunitRadicalSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ToricResolutionSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.ToroidalFans
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.WeakFactorization ToricRealization

universe u

theorem toric_model_realization (k : Type u) [Field k] [Desingularization.PerfectBaseField k] : ToricModelRealization k := by
  intro K _ _ X D m ξ Δ₀ Δ hX hfan href hproj
  have hcone : ∀ R ∈ X, coordGenerators (divisorSupport ξ R) ∈ Δ₀.cones := by
    intro R hR
    rw [← localCone_eq]
    exact (hfan _).2 ⟨R, hR, rfl⟩
  have hgen : ∀ σ₀ ∈ Δ₀.cones, ∃ S, σ₀ = coordGenerators S := by
    intro σ₀ hσ₀
    obtain ⟨R, -, rfl⟩ := (hfan σ₀).1 hσ₀
    exact ⟨divisorSupport ξ R, localCone_eq ξ R⟩
  obtain ⟨B, hB0, hB⟩ := exists_combinatorial_generators Δ₀ Δ hgen href hproj
  have hcomb : CombinatorialCondition Δ ξ X B := by
    intro R hR
    obtain ⟨-, h1, h2⟩ := hB _ (hcone R hR)
    exact ⟨h1, h2⟩
  by_cases hBne : B.Nonempty
  · refine ⟨monomialIdeal D ξ B, isIdeal_monomialIdeal hX B hB0 hBne,
      fun R _ => isMonomialIdeal_monomialIdeal B R, toricModel_eq_normalizedBlowup hX Δ hB0 hcomb, ?_⟩
    intro R' hR'
    obtain ⟨R, hR, σ, hσ, hσR, hspec, hdom⟩ := hR'
    obtain ⟨C⟩ := nonempty_monomialChart hX hR
    obtain ⟨-, h2⟩ := hcomb R hR
    rw [cone_localCone] at hσR
    exact regular_at hX Δ hB0 hBne h2 C hσ hσR hspec hdom
  · have hXe : X = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun R hR => hBne ?_
      obtain ⟨h0, -, h2⟩ := hB _ (hcone R hR)
      obtain ⟨τ, -, -, -, b, hb, -⟩ := h2 ∅ h0 (cone_subset_coordOrthant (by simp))
      exact ⟨b, hb⟩
    subst hXe
    have h0 : ∀ b ∈ ({0} : Finset (Fin m → ℤ)), ∀ i : Fin m, 0 ≤ b i := by simp
    have hcomb0 : CombinatorialCondition Δ ξ (∅ : Set (Subalgebra k K)) {0} := by
      intro R hR
      simp at hR
    refine ⟨monomialIdeal D ξ {0}, isIdeal_monomialIdeal hX {0} h0 (Finset.singleton_nonempty 0),
      fun R _ => isMonomialIdeal_monomialIdeal {0} R, toricModel_eq_normalizedBlowup hX Δ h0 hcomb0, ?_⟩
    intro R' hR'
    obtain ⟨R, hR, -⟩ := hR'
    simp at hR

end Desingularization.WeakFactorization.ToroidalFans
