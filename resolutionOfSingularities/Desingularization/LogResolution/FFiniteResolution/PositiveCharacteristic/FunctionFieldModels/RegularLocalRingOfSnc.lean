import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.FunctionFieldModelProperties
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LogCharts
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.ChartLocalization
namespace Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u

namespace LocalRingPoints
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isPoint_of_mem {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {R : Subalgebra k K} (hR : R ∈ W) :
    Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsPoint R := by
  obtain ⟨⟨s, -, -, hs, rfl⟩, -⟩ := hW
  simp only [Set.mem_iUnion] at hR
  obtain ⟨A, hA, hRA⟩ := hR
  exact ⟨A, hs A hA, hRA⟩

theorem isLocalRing_of_mem {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {R : Subalgebra k K} (hR : R ∈ W) :
    IsLocalRing R := by
  obtain ⟨A, -, p, hp, rfl⟩ := isPoint_of_mem hW hR
  exact Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.isLocalSubalgebra_iff_isLocalRing.1 (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.isLocalSubalgebra_localizationAt hp)

theorem radicalIn_eq_of_one_mem {R : Subalgebra k K} {I : Set K} (h : (1 : K) ∈ I) : radicalIn R I = (R : Set K) := by
  ext f
  refine ⟨fun hf => hf.1, fun hf => ⟨hf, 0, ?_⟩⟩
  rw [pow_zero]
  exact Submodule.subset_span h

theorem exists_span_eq_maximalIdeal_ringKrullDim_eq (R : Subalgebra k K) [IsRegularLocalRing R] :
    ∃ (m : ℕ) (z : Fin m → R), Ideal.span (Set.range z) = IsLocalRing.maximalIdeal R ∧
      ringKrullDim R = m := by
  obtain ⟨s, hs, hspan⟩ :=
    (IsNoetherian.noetherian (IsLocalRing.maximalIdeal R)).exists_span_finset_card_eq_spanFinrank
  refine ⟨s.card, fun i => (s.equivFin.symm i : R), ?_, ?_⟩
  · have e : Set.range (fun i => (s.equivFin.symm i : R)) = (s : Set R) := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        exact (s.equivFin.symm i).2
      · intro hx
        exact ⟨s.equivFin ⟨x, hx⟩, by simp⟩
    rw [e]
    exact hspan
  · rw [hs]
    exact (IsRegularLocalRing.spanFinrank_maximalIdeal).symm
end LocalRingPoints

theorem goodOfRegularOfOneMem_of_sncIffRegularMonomialBoundary (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (h : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.SncIffRegularMonomialBoundary k) : GoodOfRegularOfOneMem k := by
  intro K _ _ W π hW R hR hreg h1
  obtain ⟨m, z, hz, hd⟩ := LocalRingPoints.exists_span_eq_maximalIdeal_ringKrullDim_eq R
  have hsnc : IsSimpleNormalCrossingsAt π R := (h K π R (LocalRingPoints.isPoint_of_mem hW hR)).2 ⟨hreg, m, z, ∅, hz, hd, by
    rw [Finset.prod_empty, OneMemClass.coe_one, LocalRingPoints.radicalIn_eq_of_one_mem h1,
      LocalRingPoints.radicalIn_eq_of_one_mem (Set.mem_singleton 1)]⟩
  obtain ⟨C, -⟩ := hsnc
  exact ⟨C⟩

theorem isRegularLocalRingOfSnc_of_sncIffRegularMonomialBoundary (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (h : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.SncIffRegularMonomialBoundary k) : IsRegularLocalRingOfSnc k := by
  intro K _ _ W π hW R hR hs
  have := LocalRingPoints.isLocalRing_of_mem hW hR
  exact ((h K π R (LocalRingPoints.isPoint_of_mem hW hR)).1 hs).1
end Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
