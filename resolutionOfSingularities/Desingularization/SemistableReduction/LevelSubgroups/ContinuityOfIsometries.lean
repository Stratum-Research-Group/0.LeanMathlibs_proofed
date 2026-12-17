import Desingularization.SemistableReduction.LevelSubgroups.IsometricAutomorphisms
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.CloseSubgroup
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AnalyticFrames Desingularization.PolydiscAutomorphisms Desingularization.SemistableReduction.AffinoidFrames

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  {U : FrameSetting k p η j}

lemma ringHom_apply_eq_of_continuous (φ₁ φ₂ : U.OO →+* U.OO) (h1 : Continuous φ₁) (h2 : Continuous φ₂)
    (hO : ∀ f, φ₁ (U.jO f) = φ₂ (U.jO f)) (hA : ∀ g, φ₁ (U.jA ⟨η g, U.hL g⟩) = φ₂ (U.jA ⟨η g, U.hL g⟩))
    (x : U.OO) : φ₁ x = φ₂ x := by
  set S : Set U.OO := {y | ∃ (s : ℕ) (c : Fin s → U.O) (g : Fin s → K),
    y = ∑ i, U.jO (c i) * U.jA ⟨η (g i), U.hL (g i)⟩}
  have hS : S ⊆ {y | φ₁ y = φ₂ y} := by
    rintro _ ⟨s, c, g, rfl⟩
    simp only [Set.mem_setOf_eq, map_sum, map_mul, hO, hA]
  have hx : x ∈ closure S := Metric.mem_closure_iff.2 fun ε hε => by
    obtain ⟨s, c, g, hlt⟩ := U.dense x ε hε
    exact ⟨_, ⟨s, c, g, rfl⟩, by rw [dist_eq_norm]; exact hlt⟩
  exact ((isClosed_eq h1 h2).closure_subset_iff.2 hS) hx

lemma continuous_of_norm_map_eq (φ : U.OO →+* U.OO) (h : ∀ x, ‖φ x‖ = ‖x‖) : Continuous φ :=
  (AddMonoidHomClass.isometry_of_norm φ h).continuous

end
end Desingularization.SemistableReduction.AnalyticFrames.CloseSubgroup
