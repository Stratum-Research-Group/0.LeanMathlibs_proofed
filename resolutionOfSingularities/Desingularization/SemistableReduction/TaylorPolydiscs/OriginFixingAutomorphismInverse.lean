import Desingularization.SemistableReduction.TaylorPolydiscs.NonzeroFiberPoints
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.RecenteredComposition
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

theorem originFixingAutomorphismHasInverse : OriginFixingAutomorphismHasInverse.{u} := by
  intro j Q _ _ _ τ hτ h0
  obtain ⟨σ, hσ, hτσ, hστ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_inverse_of_isPolydiscAutomorphism hτ
  have hσ0 : ∀ m, constantCoeff (σ m) = 0 := fun m => by
    have h := congrArg constantCoeff (hτσ m)
    rw [constantCoeff_comp_of_isAutomorphism hτ h0 (isBounded_of_isIntegral (hσ.1 m).1), constantCoeff_X] at h
    exact h
  exact ⟨σ, hσ, hσ0, hστ, hτσ⟩

section
variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {j : ℕ} {P : Type u}
  [NormedField P] [IsUltrametricDist P] [Algebra k P]

theorem exists_ne_zero_mem_fiber_of_ne (hFZ : Desingularization.NonarchimedeanAnalysis.FiniteSeparableCommonZeros.{u}) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (β : Fin j → G.O)
    (hH : Desingularization.NonarchimedeanAnalysis.Polydisc.IsHomogeneousPolydisc k p G β) (H : Type u) [NormedField H] [IsUltrametricDist H] [CompleteSpace H]
    (T₁ T₂ : G.E →+* H) (d : ℝ) (hd : d < 1) (hPt : Desingularization.NonarchimedeanAnalysis.Polydisc.AgreeWithinDistance G β d T₁ T₂) (hne : T₁ ≠ T₂) :
    ∃ a ∈ Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), a ≠ 0 ∧ ‖a‖ ≤ d :=
  exists_ne_zero_mem_fiber_of_ne_of_hasInverse hFZ originFixingAutomorphismHasInverse G β hH H T₁ T₂ d hd hPt hne

end

end Desingularization.SemistableReduction.UniversalPolydiscs.RecenteredComposition
