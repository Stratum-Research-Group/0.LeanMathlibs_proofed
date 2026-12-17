import Desingularization.SemistableReduction.PthRootSeries.Overconvergence
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.AlgEquivEvaluation
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs Desingularization.SemistableReduction.AffinoidFrames

section
variable {k Q : Type u} [Field k] [NormedField Q] [Algebra k Q]

theorem continuous_algEquiv_of_norm_map (h : Q ≃ₐ[k] Q) (hh : ∀ x, ‖h x‖ = ‖x‖) : Continuous h :=
  (AddMonoidHomClass.isometry_of_norm h hh).continuous

theorem norm_algEquiv_symm_apply (h : Q ≃ₐ[k] Q) (hh : ∀ x, ‖h x‖ = ‖x‖) : ∀ x, ‖h.symm x‖ = ‖x‖ := by
  intro x
  have e := hh (h.symm x)
  rw [AlgEquiv.apply_symm_apply] at e
  exact e.symm

theorem algEquiv_tsum {ι : Type} (h : Q ≃ₐ[k] Q) (hh : ∀ x, ‖h x‖ = ‖x‖) (f : ι → Q) :
    h (∑' i, f i) = ∑' i, h (f i) :=
  Function.LeftInverse.map_tsum f (continuous_algEquiv_of_norm_map h hh) (continuous_algEquiv_of_norm_map h.symm (norm_algEquiv_symm_apply h hh))
    (fun x => h.symm_apply_apply x)

theorem algEquiv_evalAt_map {j : ℕ} {P : Type u} [Field P] (ι : P →+* Q) (h : Q ≃ₐ[k] Q)
    (hh : ∀ x, ‖h x‖ = ‖x‖) (hfix : ∀ x, h (ι x) = ι x) (a : Fin j → Q) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    h (Desingularization.NonarchimedeanAnalysis.evalTsum a (map ι f)) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => h (a m)) (map ι f) := by
  unfold Desingularization.NonarchimedeanAnalysis.evalTsum
  rw [algEquiv_tsum h hh]
  congr 1
  funext I
  rw [map_mul, coeff_map, hfix, Finsupp.prod, Finsupp.prod, map_prod]
  simp only [map_pow]

end
end Desingularization.SemistableReduction.ArtinSchreierDiscs.AlgEquivEvaluation
