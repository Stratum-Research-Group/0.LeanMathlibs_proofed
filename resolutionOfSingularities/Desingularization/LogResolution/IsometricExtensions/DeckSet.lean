import Desingularization.LogResolution.IsometricExtensions.TaylorSubConstTuple
import Desingularization.LogResolution.IsometricExtensions.PolydiscAutomorphismDescent
import Desingularization.LogResolution.IsometricExtensions.FiberThroughOrigin
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.LogResolution.FiberSystems.DeckSetTranslation
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {j : ℕ} {P : Type u} [NormedField P]
  [IsUltrametricDist P] [Algebra k P]

def IsDeckSet (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (β : Fin j → G.O) (ρ : ℝ) (Δ : Set (Fin j → G.O)) : Prop :=
  ∀ δ : Fin j → G.O, δ ∈ Δ ↔ Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism (fun m => (δ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ∧
    (∀ m, Desingularization.NonarchimedeanAnalysis.supNorm ((δ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - X m) ≤ ρ) ∧
    ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun a => (δ a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = β m

lemma hasBoundedCoeffs_boundedSubalgebra (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (f : G.O) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := (G.O_eq _).mp f.2

theorem finite_of_isDeckSet (hFZ : Desingularization.NonarchimedeanAnalysis.FiniteSeparableCommonZeros.{u}) (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (β : Fin j → G.O)
    (hj : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {Δ : Set (Fin j → G.O)} (hΔ : IsDeckSet G β ρ Δ) : Δ.Finite := by
  haveI := completeSpace_of_isLargeValuedField hP
  have hS := finite_fiberThroughOrigin_norm_le hFZ hP (fun m => hasBoundedCoeffs_boundedSubalgebra G (β m)) hj hρ1
  let c : (Fin j → G.O) → (Fin j → P) := fun δ m => constantCoeff (δ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
  have hadm : ∀ δ ∈ Δ, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ (fun m => (δ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := fun δ hδ =>
    (isPolydiscAutomorphism_of_supNorm_sub_X_le hρ1 (fun m => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hasBoundedCoeffs_boundedSubalgebra G (δ m)) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)) ((hΔ δ).1 hδ).2.1).2
  have hmaps : c '' Δ ⊆ {a ∈ Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) | ‖a‖ ≤ ρ} := by
    rintro _ ⟨δ, hδ, rfl⟩
    obtain ⟨hA, -, hfix⟩ := (hΔ δ).1 hδ
    refine ⟨⟨fun m => (hA.1 m).2, fun x => ?_⟩, (pi_norm_le_iff_of_nonneg hρ0).2 fun m =>
      ((hadm δ hδ) m).2⟩
    rw [← constantCoeff_comp (hadm δ hδ) hρ0 hρ1 (hasBoundedCoeffs_boundedSubalgebra G (β x)), hfix x]
  refine Set.Finite.of_finite_image (hS.subset hmaps) fun δ hδ δ' hδ' h => ?_
  obtain ⟨hA, -, hfix⟩ := (hΔ δ).1 hδ
  obtain ⟨hA', -, hfix'⟩ := (hΔ δ').1 hδ'
  have key := isPolydiscAutomorphism_eq_of_comp_eq_of_constantCoeff_eq (fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (fun m => hasBoundedCoeffs_boundedSubalgebra G (β m)) hj _ _ hA hA'
    hfix hfix' (fun m => congrFun h m)
  funext m
  exact Subtype.ext (congrFun key m)

end

end Desingularization.LogResolution.FiberSystems.DeckSetTranslation
