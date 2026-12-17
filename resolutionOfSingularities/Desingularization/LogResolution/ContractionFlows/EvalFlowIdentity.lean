import Desingularization.LogResolution.ContractionFlows.OverconvergenceCriteria
import Desingularization.LogResolution.PurelyInseparableApproximation.TotalDegreeTruncation
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations.ShiftedMonomials

def EvalFlowIdentityOnPolydisc : Prop := ∀ (P Q : Type u) [NormedField P] [IsUltrametricDist P] [NormedField Q]
  [IsUltrametricDist Q] [CompleteSpace Q] (ι : P →+* Q), (∀ x, ‖ι x‖ = ‖x‖) → ∀ (j : ℕ)
  (β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (i : Fin j) (lam : P) (φ : Fin j → MvPowerSeries (Option (Fin j)) P),
  (∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m)) → Desingularization.LogResolution.AlgClosedValuedFields.IsFlow β i lam φ → ∀ w : Option (Fin j) → Q, (∀ o, ‖w o‖ < 1) →
  (∀ l, ‖Desingularization.NonarchimedeanAnalysis.evalTsum w (map ι (φ l))‖ < 1) ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => Desingularization.NonarchimedeanAnalysis.evalTsum w (map ι (φ l))) (map ι (β m)) =
    Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => w (some l)) (map ι (β m)) + if m = i then ι lam * w none else 0

theorem evalFlowIdentityOnPolydisc : EvalFlowIdentityOnPolydisc := by
  intro P Q _ _ _ _ _ ι hι j β i lam φ hβ hφ w hw
  classical
  let _ : LinearOrder (Option (Fin j)) := inferInstanceAs (LinearOrder (WithBot (Fin j)))
  have hψ0 : ∀ l, constantCoeff (map ι (φ l)) = 0 := fun l => by
    rw [constantCoeff_map, (hφ.1 l).2, map_zero]
  have hψ1 : ∀ l, IsIntegralSeries (map ι (φ l)) := fun l I => by rw [coeff_map, hι]; exact (hφ.1 l).1 I
  have hβQ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map ι (β m)) := fun m => by
    obtain ⟨C, hC⟩ := hβ m
    exact ⟨C, fun I => by rw [coeff_map, hι]; exact hC I⟩
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hw
  refine ⟨fun l => (norm_evalTsum_le_of_constantCoeff_eq_zero (hψ0 l) (hψ1 l) hρ0 hρ1.le hρ).trans_lt hρ1,
    fun m => ?_⟩
  set X' : Fin j → MvPowerSeries (Option (Fin j)) Q := fun l => X (some l) with hX'
  have hX0 : ∀ l, constantCoeff (X' l) = 0 := fun l => by simp [hX']
  have hX1 : ∀ l, IsIntegralSeries (X' l) := fun l I => by
    simp only [hX', coeff_X]; split_ifs <;> simp
  have hsφ : HasSubst φ := hasSubst_of_constantCoeff_zero fun l => (hφ.1 l).2
  have hsX : HasSubst (fun l => (X (some l) : MvPowerSeries (Option (Fin j)) P)) :=
    hasSubst_of_constantCoeff_zero fun l => by simp
  have key := congrArg (fun f => Desingularization.NonarchimedeanAnalysis.evalTsum w (map ι f)) (hφ.2.2 m)
  beta_reduce at key
  rw [map_subst hsφ, evalTsum_subst hψ0 hψ1 hw (hβQ m)] at key
  rw [key, map_add, map_subst hsX]
  have eX : (fun l => map ι (X (some l) : MvPowerSeries (Option (Fin j)) P)) = X' := by
    funext l; simp [hX']
  rw [eX]
  have hB2 : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map ι (if m = i then C lam * X none else 0 :
      MvPowerSeries (Option (Fin j)) P)) := by
    split_ifs
    · rw [map_mul, map_C, map_X]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _)
    · rw [map_zero]; exact ⟨0, fun I => by simp⟩
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hw (hasBoundedCoeffs_subst X' hX0 hX1 (hβQ m)) hB2, evalTsum_subst hX0 hX1 hw (hβQ m)]
  congr 1
  · congr 1; funext l; simp [hX', Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]
  · split_ifs
    · rw [map_mul, map_C, map_X, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul hw (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]
    · rw [map_zero, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero]

end Desingularization.LogResolution.ArtinSchreierFlows
