import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.AdjoinSubfieldFG
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.AdjoinGenerators
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ClosureEqTopSums
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.IdealOperationsDefinedOver
universe u
namespace Desingularization.SemistableReduction.LevelSubrings
open MvPolynomial
theorem existsForm : ExistsForm.{u} := by
  intro kk _ g K _ _ h
  obtain ⟨n, x, hx, r, G, hG⟩ := exists_adjoin_eq_top_ker_aeval_eq_span h
  obtain ⟨L, G', hG'⟩ := exists_discretelyValuedSubfield_map_eq g G
  have hG2 : RingHom.ker (aeval x : MvPolynomial (Fin n) g.Eb →ₐ[g.Eb] K) =
      Ideal.span (Set.range fun j => map (algebraMap L.E g.Eb) (G' j)) := by
    have e : (fun j => map (algebraMap L.E g.Eb) (G' j)) = G := funext hG'
    rw [e]; exact hG
  have hE₀ : ∀ z ∈ g.E₀, algebraMap g.Eb K z ∈ adjoinSubfield L x := fun z hz =>
    Subfield.subset_closure (Or.inl ⟨z, L.le hz, rfl⟩)
  let M : IntermediateField g.Eb K :=
    (Subfield.closure (((adjoinSubfield L x : Subfield K) : Set K) ∪ Set.range (algebraMap g.Eb K))).toIntermediateField
      (fun c => Subfield.subset_closure (Or.inr ⟨c, rfl⟩))
  have hle : IntermediateField.adjoin g.Eb (Set.range x) ≤ M := by
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact Subfield.subset_closure (Or.inl (Subfield.subset_closure (Or.inr ⟨i, rfl⟩)))
  have htop : Subfield.closure (((adjoinSubfield L x : Subfield K) : Set K) ∪ Set.range (algebraMap g.Eb K)) = ⊤ := by
    refine eq_top_iff.mpr fun z _ => ?_
    have : z ∈ M := hle (by rw [hx]; exact IntermediateField.mem_top)
    exact this
  exact nonempty_functionFieldForm_of_ker_eq_span L x G' hG2 (adjoinSubfield_fg L x) (exists_eq_sum_mul_of_closure_eq_top (adjoinSubfield L x) hE₀ htop)
end Desingularization.SemistableReduction.LevelSubrings
