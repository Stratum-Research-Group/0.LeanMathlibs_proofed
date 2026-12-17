import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.InducedIsomorphism
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.AutomorphismNormalization
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AnalyticFrame Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  {U : UnitData k p η j}

lemma denseRange_eq (φ₁ φ₂ : U.OO →+* U.OO) (h1 : Continuous φ₁) (h2 : Continuous φ₂)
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

lemma continuous_of_isIso (φ : U.OO →+* U.OO) (h : ∀ x, ‖φ x‖ = ‖x‖) : Continuous φ :=
  (AddMonoidHomClass.isometry_of_norm φ h).continuous

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.AutomorphismNormalization
