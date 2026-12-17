import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.AdjoinRangeSubfieldFG
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.FiniteUniformizedExtension
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.GeneratorsRelations
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.SumsOfClosure
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.FormsOverSubfield
open MvPolynomial
theorem fieldFormExistsOverSubfield : FieldFormExistsOverSubfield.{u} := by
  intro kk _ g B K _ _ hB h
  obtain ⟨n, x, hx, r, G, hG⟩ := exists_generators_relations_of_essFiniteType h
  obtain ⟨L, G', hG'⟩ := exists_extension_mvPolynomial_descend hB G
  have hG2 : RingHom.ker (aeval x : MvPolynomial (Fin n) g.Eb →ₐ[g.Eb] K) =
      Ideal.span (Set.range fun j => map (algebraMap L.E g.Eb) (G' j)) := by
    have e : (fun j => map (algebraMap L.E g.Eb) (G' j)) = G := funext hG'
    rw [e]
    exact hG
  have hE₀ : ∀ z ∈ B, algebraMap g.Eb K z ∈ adjoinRangeSubfield L x := fun z hz =>
    Subfield.subset_closure (Or.inl ⟨z, L.le hz, rfl⟩)
  let M : IntermediateField g.Eb K :=
    (Subfield.closure (((adjoinRangeSubfield L x : Subfield K) : Set K) ∪ Set.range (algebraMap g.Eb K))).toIntermediateField
      (fun c => Subfield.subset_closure (Or.inr ⟨c, rfl⟩))
  have hle : IntermediateField.adjoin g.Eb (Set.range x) ≤ M := by
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact Subfield.subset_closure (Or.inl (Subfield.subset_closure (Or.inr ⟨i, rfl⟩)))
  have htop : Subfield.closure (((adjoinRangeSubfield L x : Subfield K) : Set K) ∪ Set.range (algebraMap g.Eb K)) = ⊤ := by
    refine eq_top_iff.mpr fun z _ => ?_
    have : z ∈ M := hle (by rw [hx]; exact IntermediateField.mem_top)
    exact this
  exact finiteUniformizedExtensionInField_nonempty_of_generators L x G' hG2 (adjoinRangeSubfield_fg L x) (exists_sum_eq_of_closure_eq_top hB (adjoinRangeSubfield L x) hE₀ htop)
end Desingularization.SemistableReduction.LevelIdeals.FormsOverSubfield
