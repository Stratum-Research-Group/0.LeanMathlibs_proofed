import Desingularization.LogResolution.HahnFieldEmbeddings.ArrowParameterValues
open IntermediateField MvPolynomial Topology
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords
namespace EvaluationAlongAlgHom
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def topologicalClosure (L : IntermediateField k Ω) : IntermediateField k Ω :=
  L.toSubfield.topologicalClosure.toIntermediateField fun c => subset_closure (L.algebraMap_mem c)

theorem mem_topologicalClosure_iff {L : IntermediateField k Ω} {x : Ω} : x ∈ topologicalClosure L ↔ x ∈ closure (L : Set Ω) := Iff.rfl

end
end EvaluationAlongAlgHom
end Desingularization.LogResolution.AdditiveWords
