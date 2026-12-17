import Desingularization.WeakFactorization.WallCharts.TorusQuotientCharts.CharacterFamilies
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.WallCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.WeakFactorization Desingularization.WeakFactorization.WallCharts.TorusQuotientCharts
universe u

theorem smoothnessCriterion (k : Type u) [Field k] [Desingularization.PerfectBaseField k] : SmoothnessCriterion k := by
  intro K _ _ C R0 A0 c' v' hA0 hR0 hmon _hv' hmax hpos hw1 hdim
  obtain ⟨a, haP, ha0, ha⟩ := hpos
  obtain ⟨ψ⟩ := nonempty_weightKer_addEquiv C hw1
  have hB := subalgebraSpectrumProperties k
  have hpt : IsPoint R0 := ⟨A0, hA0, hR0⟩
  obtain ⟨d, W, hres, hsep⟩ := base_field_good_descent_resolution k R0 hpt
  let L := logCoordinates ψ v' W haP ha0 ha hmax hres hsep (hdim d W hres hsep)
  obtain ⟨f, hfA, hfu, hsub⟩ := hB.spread hR0 (Set.finite_singleton (C.monomial a))
    (Set.singleton_subset_iff.2 (hmon a haP ha0))
  obtain ⟨hA1, hspec1⟩ := hB.away_chart hA0 hfA hfu.2.1
  have hR1 : R0 ∈ _root_.Desingularization.LogRegularModels.spec (away A0 f) := by
    rw [hspec1]; exact ⟨hR0, hfu⟩
  let π : _root_.Desingularization.LogRegularModels.IdealSheaf k K :=
    fun R => _root_.Desingularization.LogRegularModels.spanIn R {C.monomial a}
  have hgen : ∃ S : Set K, S.Finite ∧ IsGeneratedOn (away A0 f) π S :=
    ⟨{C.monomial a}, Set.finite_singleton _, hsub, fun _ _ => rfl⟩
  obtain ⟨s, hsA, hsu, a₀, hE⟩ := base_field_good_charts k K π (away A0 f) R0 hA1 hR1 hgen L
  obtain ⟨hA2, hspec2⟩ := hB.away_chart hA1 hsA hsu.2.1
  have hR2 : R0 ∈ _root_.Desingularization.LogRegularModels.spec (away (away A0 f) s) := by
    rw [hspec2]; exact ⟨hR1, hsu⟩
  obtain ⟨hind, -⟩ := base_field_separating_basis k K π R0 hpt L
  refine ⟨away (away A0 f) s, c' + d, Fin.append v' W, hA2, hR2,
    isCharacterFamily_of_algebraicIndependent ψ v' W hind, ?_⟩
  rw [monomialAlgebra_eq ψ v' W]
  obtain ⟨hle, het⟩ := hE.2.2.2.2.1
  exact Desingularization.SemistableReduction.BallFamilies.QuotientUnramifiedOverMonomials.isFormallyUnramifiedInclusion_of_isEtaleInclusion hle het

end Desingularization.WeakFactorization.WallCharts
