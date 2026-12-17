import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.FaceIdeals.FaceIdeal
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.FaceIdealPrime
noncomputable section
open scoped BigOperators
universe u
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts

theorem faceIdealPrime_of_discretelyValuedBaseSubfield {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] : FaceIdealPrime vk := by
  intro K _ _ r c d e Q F y W hOM hL _ h1 hnz hm hface
  have hF : {q | q ∈ F ∧ q.1 ≠ 0} = F := Set.ext fun q => ⟨fun h => h.1, fun h => ⟨h, hnz q h⟩⟩
  have hfc := MonomialFaces.isNonzeroFace_of_isPolytopeMonoid hOM hface
  rw [hF] at hfc
  obtain ⟨p, hp, hmem, -, hle⟩ := MonomialFaces.exists_isPrime_monomialTerm_mem_iff_not_mem_face hL hfc h1 hm
  refine ⟨p, hp, fun x q hq hx => ?_, hle⟩
  rw [← hmem q hq]
  have hx' : x = ⟨monomialTerm e q, MonomialFaces.monomialTerm_mem_monoidTermAlgebra hq⟩ := Subtype.ext hx
  rw [hx']

end Desingularization.SemistableReduction.LevelIdeals
