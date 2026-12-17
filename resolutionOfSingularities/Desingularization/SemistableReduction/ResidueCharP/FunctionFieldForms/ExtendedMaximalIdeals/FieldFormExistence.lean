import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.LevelFieldAdjoinFG
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.EssFiniteTypePresentation
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.ClosureEqTopSums
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
universe u
namespace Desingularization.SemistableReduction.LevelIdeals
open MvPolynomial
theorem fieldFormExists : FieldFormExists.{u} := by
  intro kk _ g K _ _ h
  obtain ⟨n, x, hx, r, G, hG⟩ := exists_adjoin_eq_top_and_ker_eq_span_of_essFiniteType h
  obtain ⟨L, G', hG'⟩ := exists_discreteSubfield_polynomials_map_eq g G
  have hG2 : RingHom.ker (aeval x : MvPolynomial (Fin n) g.Eb →ₐ[g.Eb] K) =
      Ideal.span (Set.range fun j => map (algebraMap L.E g.Eb) (G' j)) := by
    have e : (fun j => map (algebraMap L.E g.Eb) (G' j)) = G := funext hG'
    rw [e]; exact hG
  have hE₀ : ∀ z ∈ g.E₀, algebraMap g.Eb K z ∈ levelFieldAdjoin L x := fun z hz =>
    Subfield.subset_closure (Or.inl ⟨z, L.le hz, rfl⟩)
  let M : IntermediateField g.Eb K :=
    (Subfield.closure (((levelFieldAdjoin L x : Subfield K) : Set K) ∪ Set.range (algebraMap g.Eb K))).toIntermediateField
      (fun c => Subfield.subset_closure (Or.inr ⟨c, rfl⟩))
  have hle : IntermediateField.adjoin g.Eb (Set.range x) ≤ M := by
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact Subfield.subset_closure (Or.inl (Subfield.subset_closure (Or.inr ⟨i, rfl⟩)))
  have htop : Subfield.closure (((levelFieldAdjoin L x : Subfield K) : Set K) ∪ Set.range (algebraMap g.Eb K)) = ⊤ := by
    refine eq_top_iff.mpr fun z _ => ?_
    have : z ∈ M := hle (by rw [hx]; exact IntermediateField.mem_top)
    exact this
  exact nonempty_functionFieldForm_of_ker_eq_span L x G' hG2 (levelFieldAdjoin_fg L x) (exists_sum_algebraMap_mul_of_closure_eq_top (levelFieldAdjoin L x) hE₀ htop)
end Desingularization.SemistableReduction.LevelIdeals
