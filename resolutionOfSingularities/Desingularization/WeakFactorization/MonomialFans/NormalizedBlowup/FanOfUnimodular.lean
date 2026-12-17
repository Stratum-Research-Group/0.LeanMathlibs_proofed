import Desingularization.WeakFactorization.MonomialFans.NormalizedBlowup.ToricModelComparison
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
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
namespace Desingularization.WeakFactorization.MonomialFans.NormalizedBlowup
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization

universe u

theorem normalizedBlowup_isFan_of_unimodular (k : Type u) [Field k] [Desingularization.PerfectBaseField k]
    (hfree : ∀ (K : Type u) [Field K] [Algebra k K] (X : _root_.Desingularization.LogRegularModels.Model k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (m : ℕ)
      (ξ : Fin m → Subalgebra k K) (KK : _root_.Desingularization.LogRegularModels.IdealSheaf k K), _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ → _root_.Desingularization.LogRegularModels.IsCoherentIdeal X KK → (∀ R ∈ X, _root_.Desingularization.LogRegularModels.IsMonomialIdeal D KK R) →
      (∀ R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X KK, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings (_root_.Desingularization.LogRegularModels.pullback X D) R) → UnimodularVertexHypothesis X D ξ KK) : _root_.Desingularization.WeakFactorization.ToroidalFans.NormalizedBlowupFan' k := by
  intro K _ _ X D m ξ Δ₀ KK hX hfan hKK hM _hreg hsnc
  have hu : UnimodularVertexHypothesis X D ξ KK := hfree K X D m ξ KK hX hKK hM hsnc
  obtain ⟨Δ, hΔ, hproj, hface⟩ := exists_normalFan (newtonDataOfSnc hX hKK hM hu)
  have hcones : Δ₀.cones = (newtonDataOfSnc hX hKK hM hu).strata.image unitVectors := by
    ext σ
    rw [hfan σ, Finset.mem_image]
    constructor
    · rintro ⟨R, hR, rfl⟩
      exact ⟨componentIndices ξ R, mem_componentSupports.2 ⟨R, hR, rfl⟩, (localCone_eq_unitVectors R).symm⟩
    · rintro ⟨S, hS, rfl⟩
      obtain ⟨R, hR, rfl⟩ := mem_componentSupports.1 hS
      exact ⟨R, hR, localCone_eq_unitVectors R⟩
  obtain ⟨href, hpr⟩ := hproj Δ₀ hcones
  exact ⟨Δ, href, hpr, normalizedBlowup_eq_toricModel hX hKK hM hu Δ hΔ hface⟩

end Desingularization.WeakFactorization.MonomialFans.NormalizedBlowup
