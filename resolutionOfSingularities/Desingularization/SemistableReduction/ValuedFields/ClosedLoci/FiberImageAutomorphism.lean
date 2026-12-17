import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.FiberImageIsometry
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberExtension
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

theorem isAutomorphism_inv : IsAutomorphismInvariant.{u} := by
  intro j Q _ _ _ τ hτ h0
  obtain ⟨σ, hσ, hτσ, hστ⟩ := Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.isAutomorphism_inv hτ
  have hσ0 : ∀ m, constantCoeff (σ m) = 0 := fun m => by
    have h := congrArg constantCoeff (hτσ m)
    rw [constantCoeff_comp_of_constantCoeff_eq_zero hτ h0 (isBounded_of_isIntegral (hσ.1 m).1), constantCoeff_X] at h
    exact h
  exact ⟨σ, hσ, hσ0, hστ, hτσ⟩

section
variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {j : ℕ} {P : Type u}
  [NormedField P] [IsUltrametricDist P] [Algebra k P]

theorem fiber_eq_image_of_isAutomorphism (hFZ : FiniteZeros.{u}) (G : GlobalFrame p j P) (β : Fin j → G.O)
    (hH : PropertyDatum k p G β) (H : Type u) [NormedField H] [IsUltrametricDist H] [CompleteSpace H]
    (T₁ T₂ : G.E →+* H) (d : ℝ) (hd : d < 1) (hPt : partner G β d T₁ T₂) (hne : T₁ ≠ T₂) :
    ∃ a ∈ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.fiber fun m => (β m : series j P), a ≠ 0 ∧ ‖a‖ ≤ d :=
  fiber_eq_image hFZ isAutomorphism_inv G β hH H T₁ T₂ d hd hPt hne

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberExtension
