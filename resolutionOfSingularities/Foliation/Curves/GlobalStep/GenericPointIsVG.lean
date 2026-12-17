import Foliation.Curves.GlobalStep.VeryGoodPointStatements
import Foliation.Curves.GlobalStep.ZariskiModelSpaces
import Foliation.Compat.Algebra.ValuativeBlowupProperties

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Statement.CompleteModels

universe u

theorem inLogCanonicalLocus_top {k K : Type u} [Field k] [Field K] [Algebra k K] (D : Derivation k K K) (hD : D ≠ 0) :
    InLogCanonicalLocus k D (⊤ : Subalgebra k K) := by
  obtain ⟨s, hs⟩ : ∃ s, D s ≠ 0 := by
    by_contra h
    push Not at h
    exact hD (Derivation.ext h)
  refine ⟨1, ⟨fun _ _ => Algebra.mem_top, fun l' _ => ⟨l', Algebra.mem_top, (mul_one _).symm⟩⟩,
    Or.inl ⟨s, Algebra.mem_top, ?_⟩⟩
  rintro (h | h)
  · exact hs (by simpa using h)
  · exact h Algebra.mem_top

theorem genericPointVeryGood : GenericPointVeryGood.{u} := by
  intro k K _ _ _ _ D hD sX AX hXc hs W hW
  have := perfectBaseField_of_charZero' k
  have hX := isVariety_spaceOfAffineCharts hXc hs
  obtain ⟨J, hJ, -, rfl, -⟩ := hW
  have hWv := ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k).var hX hJ).1
  have htop : (⊤ : Subalgebra k K) ∈ normalizedBlowup (spaceOfAffineCharts AX) J := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k).top hWv
  exact ⟨htop, htop, ⊤, (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k).top hX, ⟨le_rfl, subset_rfl⟩, Or.inl (inLogCanonicalLocus_top D hD)⟩

end Foliation.Curves.GlobalStep
