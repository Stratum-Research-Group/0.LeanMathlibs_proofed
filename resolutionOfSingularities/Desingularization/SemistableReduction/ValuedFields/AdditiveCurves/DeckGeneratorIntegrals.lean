import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.DeckTransformationDescent
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DeckTransformations
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

section
variable {j : ℕ} {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]

lemma integral_comp {τ σ : Fin j → series j Q} (hτ : unitIntervalSet τ) (hσ : unitIntervalSet σ) :
    unitIntervalSet fun a => comparison τ (σ a) := by
  obtain ⟨ρ, h0, h1, hA, -⟩ := exists_admissible hτ (a := 0) (fun m => by simp)
  intro a
  refine ⟨fun I => (norm_coeff_le_supNorm (hasBoundedCoeffs_comp hA h0 h1.le (hσ.isBounded a)) I).trans
    ((supNorm_comp_le hA h0 h1.le (hσ.isBounded a)).trans (supNorm_le zero_le_one (hσ a).1)), ?_⟩
  rw [constantCoeff_comp hτ (hσ.isBounded a)]
  exact eval_mem_domain hσ (fun m => (hτ m).2) a

lemma eval_comp {τ σ : Fin j → series j Q} (hτ : unitIntervalSet τ) (hσ : unitIntervalSet σ) {x : Fin j → Q} (hx : IsInDomain x) :
    eval (fun a => comparison τ (σ a)) x = eval σ (eval τ x) := by
  funext a
  exact evalAt_comp hτ hx (hσ.isBounded a)

lemma eval_X {x : Fin j → Q} : eval (fun m => (X m : series j Q)) x = x := by
  funext m
  simp [eval, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.eval_X]

variable (g : Q ≃+* Q) (hg : ∀ x, ‖g x‖ = ‖x‖)
include hg

lemma g_spec : ∀ x, ‖g.symm x‖ = ‖x‖ := fun x => by rw [← hg, RingEquiv.apply_symm_apply]

lemma g_mem_domain {x : Fin j → Q} (hx : IsInDomain x) : IsInDomain fun m => g (x m) := fun m => by
  rw [hg]
  exact hx m

lemma mem_of_mem_generators {x : Fin j → Q} (hx : IsInDomain x) : IsInDomain fun m => g.symm (x m) := fun m => by
  rw [g_spec g hg]
  exact hx m

lemma evalAt_map_g {x : Fin j → Q} (hx : IsInDomain x) {f : series j Q} (hf : IsBounded f) :
    evalAt x (map (g : Q →+* Q) f) = g (evalAt (fun m => g.symm (x m)) f) := by
  have := evalAt_map (g : Q →+* Q) hg (mem_of_mem_generators g hg hx) hf
  simpa using this

lemma eval_map_g {σ : Fin j → series j Q} (hσ : unitIntervalSet σ) {x : Fin j → Q} (hx : IsInDomain x) :
    eval (fun a => map (g : Q →+* Q) (σ a)) x = fun m => g (eval σ (fun l => g.symm (x l)) m) := by
  funext m
  exact evalAt_map_g g hg hx (hσ.isBounded m)

lemma integral_map {σ : Fin j → series j Q} (hσ : unitIntervalSet σ) : unitIntervalSet fun a => map (g : Q →+* Q) (σ a) :=
  unitIntegral_map (g : Q →+* Q) hg hσ

end
end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DeckTransformations
