import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.ProperFlowConditions
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.RationalApproximation
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {k Q : Type u} [Field k] [NormedField Q] [Algebra k Q]

theorem continuous_equiv (h : Q ≃ₐ[k] Q) (hh : ∀ x, ‖h x‖ = ‖x‖) : Continuous h :=
  (AddMonoidHomClass.isometry_of_norm h hh).continuous

theorem equiv_symm (h : Q ≃ₐ[k] Q) (hh : ∀ x, ‖h x‖ = ‖x‖) : ∀ x, ‖h.symm x‖ = ‖x‖ := by
  intro x
  have hx := hh (h.symm x)
  simp only [AlgEquiv.apply_symm_apply] at hx
  exact hx.symm

theorem equiv_tsum {ι : Type} (h : Q ≃ₐ[k] Q) (hh : ∀ x, ‖h x‖ = ‖x‖) (f : ι → Q) :
    h (∑' i, f i) = ∑' i, h (f i) :=
  Function.LeftInverse.map_tsum f (continuous_equiv h hh) (continuous_equiv h.symm (equiv_symm h hh))
    (fun x => h.symm_apply_apply x)

theorem equiv_evalAt {j : ℕ} {P : Type u} [Field P] (ι : P →+* Q) (h : Q ≃ₐ[k] Q)
    (hh : ∀ x, ‖h x‖ = ‖x‖) (hfix : ∀ x, h (ι x) = ι x) (a : Fin j → Q) (f : series j P) :
    h (evalAt a (map ι f)) = evalAt (fun m => h (a m)) (map ι f) := by
  unfold evalAt
  rw [equiv_tsum h hh]
  congr 1
  funext I
  rw [map_mul, coeff_map, hfix, Finsupp.prod, Finsupp.prod, map_prod]
  simp only [map_pow]

end
end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.RationalApproximation
