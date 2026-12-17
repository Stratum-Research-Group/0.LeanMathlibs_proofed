import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.ProperFlowConditions
import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.TruncationEvaluation
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.OrthogonalTruncation

def FlowEvaluation : Prop := ∀ (P Q : Type u) [NormedField P] [IsUltrametricDist P] [NormedField Q]
  [IsUltrametricDist Q] [CompleteSpace Q] (ι : P →+* Q), (∀ x, ‖ι x‖ = ‖x‖) → ∀ (j : ℕ)
  (β : Fin j → series j P) (i : Fin j) (lam : P) (φ : Fin j → MvPowerSeries (Option (Fin j)) P),
  (∀ m, IsBounded (β m)) → Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsFlow β i lam φ → ∀ w : Option (Fin j) → Q, (∀ o, ‖w o‖ < 1) →
  (∀ l, ‖evalAt w (map ι (φ l))‖ < 1) ∧ ∀ m, evalAt (fun l => evalAt w (map ι (φ l))) (map ι (β m)) =
    evalAt (fun l => w (some l)) (map ι (β m)) + if m = i then ι lam * w none else 0

theorem exists_root_of_approximate_root : FlowEvaluation := by
  intro P Q _ _ _ _ _ ι hι j β i lam φ hβ hφ w hw
  classical
  let _ : LinearOrder (Option (Fin j)) := inferInstanceAs (LinearOrder (WithBot (Fin j)))
  have hψ0 : ∀ l, constantCoeff (map ι (φ l)) = 0 := fun l => by
    rw [constantCoeff_map, (hφ.1 l).2, map_zero]
  have hψ1 : ∀ l, integralElements (map ι (φ l)) := fun l I => by rw [coeff_map, hι]; exact (hφ.1 l).1 I
  have hβQ : ∀ m, IsBounded (map ι (β m)) := fun m => by
    obtain ⟨C, hC⟩ := hβ m
    exact ⟨C, fun I => by rw [coeff_map, hι]; exact hC I⟩
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.exists_radius hw
  refine ⟨fun l => (norm_evalAt_le_of_const (hψ0 l) (hψ1 l) hρ0 hρ1.le hρ).trans_lt hρ1,
    fun m => ?_⟩
  set X' : Fin j → MvPowerSeries (Option (Fin j)) Q := fun l => X (some l) with hX'
  have hX0 : ∀ l, constantCoeff (X' l) = 0 := fun l => by simp [hX']
  have hX1 : ∀ l, integralElements (X' l) := fun l I => by
    simp only [hX', coeff_X]; split_ifs <;> simp
  have hsφ : HasSubst φ := hasSubst_of_constantCoeff_zero fun l => (hφ.1 l).2
  have hsX : HasSubst (fun l => (X (some l) : MvPowerSeries (Option (Fin j)) P)) :=
    hasSubst_of_constantCoeff_zero fun l => by simp
  have key := congrArg (fun f => evalAt w (map ι f)) (hφ.2.2 m)
  beta_reduce at key
  rw [map_subst hsφ, evalAt_subst hψ0 hψ1 hw (hβQ m)] at key
  rw [key, map_add, map_subst hsX]
  have eX : (fun l => map ι (X (some l) : MvPowerSeries (Option (Fin j)) P)) = X' := by
    funext l; simp [hX']
  rw [eX]
  have hB2 : IsBounded (map ι (if m = i then C lam * X none else 0 :
      MvPowerSeries (Option (Fin j)) P)) := by
    split_ifs
    · rw [map_mul, map_C, map_X]; exact hasBoundedCoeffs_mul (hasBoundedCoeffs_C _) (hasBoundedCoeffs_X _)
    · rw [map_zero]; exact ⟨0, fun I => by simp⟩
  rw [eval_add hw (hasBoundedCoeffs_subst X' hX0 hX1 (hβQ m)) hB2, evalAt_subst hX0 hX1 hw (hβQ m)]
  congr 1
  · congr 1; funext l; simp [hX', eval_X]
  · split_ifs
    · rw [map_mul, map_C, map_X, eval_mul hw (hasBoundedCoeffs_C _) (hasBoundedCoeffs_X _), eval_C, eval_X]
    · rw [map_zero, eval_zero]

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting
