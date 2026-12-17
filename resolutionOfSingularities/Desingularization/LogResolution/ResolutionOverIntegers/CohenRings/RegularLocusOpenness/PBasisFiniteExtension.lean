import Desingularization.LogResolution.FFiniteResolution.PBasis.PDegreeTranscendenceDegree
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.DimensionPDegreeFlatLocus
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity
namespace PBasisBaseChange

variable {p : ℕ} [hp : Fact p.Prime]

theorem isPBasis_base_of_isPBasis {k : Type u} [Field k] [CharP k p] {c : ℕ} {b : Fin c → k} (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsPBasis p b) :
    Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p b := by
  rw [Desingularization.LogResolution.PBasisDegree.PDegree.isPBasis_iff]
  refine ⟨?_, ?_⟩
  · exact (Desingularization.LogResolution.PBasisDegree.PDegree.top_le_span_pMonomial_iff p b).1 (le_of_eq h.2.symm)
  · exact (Desingularization.LogResolution.PBasisDegree.PDegree.linearIndependent_pMonomial_iff p b).1 h.1

theorem isPBasis_of_isPBasis_base {k : Type u} [Field k] [CharP k p] {c : ℕ} {b : Fin c → k} (h : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p b) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsPBasis p b := by
  rw [Desingularization.LogResolution.PBasisDegree.PDegree.isPBasis_iff] at h
  refine ⟨?_, ?_⟩
  · exact (Desingularization.LogResolution.PBasisDegree.PDegree.linearIndependent_pMonomial_iff p b).2 h.2
  · exact eq_top_iff.2 ((Desingularization.LogResolution.PBasisDegree.PDegree.top_le_span_pMonomial_iff p b).2 h.1)

end PBasisBaseChange

theorem existsPBasisOfFiniteExtension : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsPBasisOfFiniteExtension.{u} := by
  intro p _ κ L _ _ _ _ _ _ ee b hb
  obtain ⟨b', hb'⟩ :=
    Desingularization.LogResolution.PBasisDegree.PDegree.hasPDegree_of_finiteDimensional p (K := κ) (M := L) ee ⟨b, PBasisBaseChange.isPBasis_base_of_isPBasis hb⟩
  exact ⟨b', PBasisBaseChange.isPBasis_of_isPBasis_base hb'⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity
