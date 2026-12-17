import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.TaylorExpansionInjectivity
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.DeckTransformationDescent
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.FiberImageAutomorphism
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberExtension
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {j : ℕ} {P : Type u} [NormedField P]
  [IsUltrametricDist P] [Algebra k P]

def IsDeckTransformationSet (G : GlobalFrame p j P) (β : Fin j → G.O) (ρ : ℝ) (Δ : Set (Fin j → G.O)) : Prop :=
  ∀ δ : Fin j → G.O, δ ∈ Δ ↔ IsAutomorphism (fun m => (δ m : series j P)) ∧
    (∀ m, supNorm ((δ m : series j P) - X m) ≤ ρ) ∧
    ∀ m, comparison (fun a => (δ a : series j P)) (β m : series j P) = β m

lemma hasBoundedCoeffs_integers (G : GlobalFrame p j P) (f : G.O) : IsBounded (f : series j P) := (G.O_eq _).mp f.2

theorem finite_exceptionalSet (hFZ : FiniteZeros.{u}) (hP : LargeAction k P) (G : GlobalFrame p j P) (β : Fin j → G.O)
    (hj : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian fun m => (β m : series j P))) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {Δ : Set (Fin j → G.O)} (hΔ : IsDeckTransformationSet G β ρ Δ) : Δ.Finite := by
  haveI := completeSpace_of_le hP
  have hS := fiber_finite hFZ hP (fun m => hasBoundedCoeffs_integers G (β m)) hj hρ1
  let c : (Fin j → G.O) → (Fin j → P) := fun δ m => constantCoeff (δ m : series j P)
  have hadm : ∀ δ ∈ Δ, IsAdmissible ρ (fun m => (δ m : series j P)) := fun δ hδ =>
    (isAutomorphism_of_displacement hρ1 (fun m => hasBoundedCoeffs_sub (hasBoundedCoeffs_integers G (δ m)) (hasBoundedCoeffs_X m)) ((hΔ δ).1 hδ).2.1).2
  have hmaps : c '' Δ ⊆ {a ∈ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.fiber fun m => (β m : series j P) | ‖a‖ ≤ ρ} := by
    rintro _ ⟨δ, hδ, rfl⟩
    obtain ⟨hA, -, hfix⟩ := (hΔ δ).1 hδ
    refine ⟨⟨fun m => (hA.1 m).2, fun x => ?_⟩, (pi_norm_le_iff_of_nonneg hρ0).2 fun m =>
      ((hadm δ hδ) m).2⟩
    rw [← constantCoeff_comp (hadm δ hδ) hρ0 hρ1 (hasBoundedCoeffs_integers G (β x)), hfix x]
  refine Set.Finite.of_finite_image (hS.subset hmaps) fun δ hδ δ' hδ' h => ?_
  obtain ⟨hA, -, hfix⟩ := (hΔ δ).1 hδ
  obtain ⟨hA', -, hfix'⟩ := (hΔ δ').1 hδ'
  have := deckTransformation_unique (fun m => (β m : series j P)) (fun m => hasBoundedCoeffs_integers G (β m)) hj _ _ hA hA' hfix
    hfix' (fun m => congrFun h m)
  funext m
  exact Subtype.ext (congrFun this m)

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberExtension
