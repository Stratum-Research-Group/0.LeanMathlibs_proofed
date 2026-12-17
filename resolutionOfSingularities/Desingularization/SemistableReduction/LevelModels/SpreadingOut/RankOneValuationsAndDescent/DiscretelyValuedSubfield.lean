import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FinsetAdjoinSubfield
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FinsetCoeffs
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.CoeffLift
universe u
namespace Desingularization.SemistableReduction.LevelSubrings
open MvPolynomial
variable {kk : Type u} [Field kk]
theorem exists_discretelyValuedSubfield_map_eq (g : ValuedGround kk) {n r : ℕ} (G : Fin r → MvPolynomial (Fin n) g.Eb) :
    ∃ L : DiscretelyValuedSubfield g, ∃ G' : Fin r → MvPolynomial (Fin n) L.E, ∀ j, map (algebraMap L.E g.Eb) (G' j) = G j := by
  classical
  obtain ⟨s, hs⟩ := exists_finset_coeff_mem G
  obtain ⟨L, hL⟩ := DiscretelyValuedSubfield.exists_subfield_eq_adjoin_finset g s
  have hc : ∀ j mm, coeff mm (G j) ∈ L.E := by
    intro j mm
    by_cases h0 : coeff mm (G j) = 0
    · rw [h0]
      exact L.E.zero_mem
    · rw [hL]
      exact IntermediateField.subset_adjoin _ _ (Or.inr (hs j mm h0))
  refine ⟨L, fun j => (exists_map_eq_of_coeff_mem L.E (G j) (hc j)).choose, fun j => ?_⟩
  exact (exists_map_eq_of_coeff_mem L.E (G j) (hc j)).choose_spec
end Desingularization.SemistableReduction.LevelSubrings
