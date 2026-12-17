import Desingularization.LogResolution.ContractionFlows.OverconvergenceCriteria
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.RationalApproximation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations

section
variable {k Q : Type u} [Field k] [NormedField Q] [Algebra k Q]

theorem continuous_of_norm_map_eq (h : Q ≃ₐ[k] Q) (hh : ∀ x, ‖h x‖ = ‖x‖) : Continuous h :=
  (AddMonoidHomClass.isometry_of_norm h hh).continuous

theorem norm_symm_apply_eq (h : Q ≃ₐ[k] Q) (hh : ∀ x, ‖h x‖ = ‖x‖) : ∀ x, ‖h.symm x‖ = ‖x‖ := by
  intro x
  have e := hh (h.symm x)
  rw [AlgEquiv.apply_symm_apply] at e
  exact e.symm

theorem map_tsum_of_norm_map_eq {ι : Type} (h : Q ≃ₐ[k] Q) (hh : ∀ x, ‖h x‖ = ‖x‖) (f : ι → Q) :
    h (∑' i, f i) = ∑' i, h (f i) :=
  Function.LeftInverse.map_tsum f (continuous_of_norm_map_eq h hh) (continuous_of_norm_map_eq h.symm (norm_symm_apply_eq h hh))
    (fun x => h.symm_apply_apply x)

theorem map_evalTsum_of_norm_map_eq {j : ℕ} {P : Type u} [Field P] (ι : P →+* Q) (h : Q ≃ₐ[k] Q)
    (hh : ∀ x, ‖h x‖ = ‖x‖) (hfix : ∀ x, h (ι x) = ι x) (a : Fin j → Q) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    h (Desingularization.NonarchimedeanAnalysis.evalTsum a (map ι f)) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => h (a m)) (map ι f) := by
  unfold Desingularization.NonarchimedeanAnalysis.evalTsum
  rw [map_tsum_of_norm_map_eq h hh]
  congr 1
  funext I
  rw [map_mul, coeff_map, hfix, Finsupp.prod, Finsupp.prod, map_prod]
  simp only [map_pow]

end
end Desingularization.LogResolution.ArtinSchreierFlows.RationalApproximation
