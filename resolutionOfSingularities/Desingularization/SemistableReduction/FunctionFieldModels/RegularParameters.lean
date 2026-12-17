import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelProperties
import Desingularization.SemistableReduction.LogChartAlgebra.LogCharts
import Desingularization.SemistableReduction.LogChartAlgebra.LocalizationAndDomination
namespace Desingularization.SemistableReduction.SchemeModels
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u

namespace RegularParameters
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isPoint_of_mem {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) {R : Subalgebra k K} (hR : R ∈ W) :
    Desingularization.SemistableReduction.BirationalAlgebra.IsPoint R := by
  obtain ⟨⟨s, -, -, hs, rfl⟩, -⟩ := hW
  simp only [Set.mem_iUnion] at hR
  obtain ⟨A, hA, hRA⟩ := hR
  exact ⟨A, hs A hA, hRA⟩

theorem isLocalRing_of_mem {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) {R : Subalgebra k K} (hR : R ∈ W) :
    IsLocalRing R := by
  obtain ⟨A, -, p, hp, rfl⟩ := isPoint_of_mem hW hR
  exact Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isLocalSubalgebra_iff_isLocalRing.1 (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isLocalSubalgebra_localizationAt hp)

theorem rad_eq_of_one_mem {R : Subalgebra k K} {I : Set K} (h : (1 : K) ∈ I) : Desingularization.LogRegularModels.radical R I = (R : Set K) := by
  ext f
  refine ⟨fun hf => hf.1, fun hf => ⟨hf, 0, ?_⟩⟩
  rw [pow_zero]
  exact Submodule.subset_span h

theorem exists_regularSystemOfParameters (R : Subalgebra k K) [IsRegularLocalRing R] :
    ∃ (m : ℕ) (z : Fin m → R), Ideal.span (Set.range z) = IsLocalRing.maximalIdeal R ∧
      ringKrullDim R = m := by
  obtain ⟨s, hs, hspan⟩ :=
    (IsNoetherian.noetherian (IsLocalRing.maximalIdeal R)).exists_span_finset_card_eq_spanFinrank
  refine ⟨s.card, fun i => (s.equivFin.symm i : R), ?_, ?_⟩
  · have e : Set.range (fun i => (s.equivFin.symm i : R)) = (s : Set R) := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩; exact (s.equivFin.symm i).2
      · intro hx; exact ⟨s.equivFin ⟨x, hx⟩, by simp⟩
    rw [e]; exact hspan
  · rw [hs]; exact (IsRegularLocalRing.spanFinrank_maximalIdeal).symm
end RegularParameters

theorem goodOfRegularUnitIdeal_of_sncIffRegularParameters (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (h : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.SncIffRegularParameters k) : GoodOfRegularUnitIdeal k := by
  intro K _ _ W π hW R hR hreg h1
  obtain ⟨m, z, hz, hd⟩ := RegularParameters.exists_regularSystemOfParameters R
  have hsnc : Desingularization.LogRegularModels.IsRegularWithNormalCrossings π R := (h K π R (RegularParameters.isPoint_of_mem hW hR)).2 ⟨hreg, m, z, ∅, hz, hd, by
    rw [Finset.prod_empty, OneMemClass.coe_one, RegularParameters.rad_eq_of_one_mem h1,
      RegularParameters.rad_eq_of_one_mem (Set.mem_singleton 1)]⟩
  obtain ⟨C, -⟩ := hsnc
  exact ⟨C⟩

end Desingularization.SemistableReduction.SchemeModels
