import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.MaximalConnectedExtension
open Polynomial IntermediateField
open scoped NNReal TensorProduct

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DiskConnectedness
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.TowerConnectedness

variable (p : ℕ)

def typeTwoPoint : Prop :=
  ∀ (C S : Type u) [NormedField C] [NormedField S] [IsUltrametricDist S] [IsAlgClosed S]
    [NormedAlgebra C S] (T : S) (s : Finset S), BaseData p C → Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete C →
    (∀ c : C, 1 ≤ ‖T - algebraMap C S c‖) → ‖T‖ = 1 →
    (∀ x ∈ s, ∃ P : S[X], P.Separable ∧ P.eval x = 0 ∧ ∀ i, P.coeff i ∈ adjoin C {T}) →
    ∀ (N' : Type u) [NormedField N'] [IsUltrametricDist N'] [NormedAlgebra C N'],
      _root_.IsConnected (specPair C (adjoin C (insert T (s : Set S))) N')

variable {p}

theorem tsub_le {N : Type u} [NormedField N] [IsUltrametricDist N] (x y : N) :
    ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa [sub_eq_add_neg, norm_neg] using IsUltrametricDist.norm_add_le_max x (-y)

theorem spectralNorm_iSup_attained {C N : Type u} [NormedField C] [NormedField N] [IsUltrametricDist N]
    [NormedAlgebra C N]
    (hs : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete C) (a : N) :
    ∃ c₀ : C, ∀ c : C, ‖a - algebraMap C N c₀‖ ≤ ‖a - algebraMap C N c‖ := by
  obtain ⟨c₀, hc₀⟩ := hs (Set.range fun c : C => (c, ‖a - algebraMap C N c‖)) (Set.range_nonempty _)
    (by
      rintro _ ⟨c₁, rfl⟩ _ ⟨c₂, rfl⟩
      simp only
      rcases le_total ‖a - algebraMap C N c₁‖ ‖a - algebraMap C N c₂‖ with h | h
      · refine ⟨c₁, Metric.mem_closedBall_self (norm_nonneg _), ?_⟩
        rw [Metric.mem_closedBall, dist_eq_norm, ← norm_algebraMap' N, map_sub]
        calc ‖algebraMap C N c₁ - algebraMap C N c₂‖
            = ‖(a - algebraMap C N c₂) - (a - algebraMap C N c₁)‖ := by congr 1; ring
          _ ≤ max ‖a - algebraMap C N c₂‖ ‖a - algebraMap C N c₁‖ :=
            tsub_le _ _
          _ = ‖a - algebraMap C N c₂‖ := max_eq_left h
      · refine ⟨c₂, ?_, Metric.mem_closedBall_self (norm_nonneg _)⟩
        rw [Metric.mem_closedBall, dist_eq_norm, ← norm_algebraMap' N, map_sub]
        calc ‖algebraMap C N c₂ - algebraMap C N c₁‖
            = ‖(a - algebraMap C N c₁) - (a - algebraMap C N c₂)‖ := by congr 1; ring
          _ ≤ max ‖a - algebraMap C N c₁‖ ‖a - algebraMap C N c₂‖ :=
            tsub_le _ _
          _ = ‖a - algebraMap C N c₁‖ := max_eq_left h)
  refine ⟨c₀, fun c => ?_⟩
  have h1 : ‖c₀ - c‖ ≤ ‖a - algebraMap C N c‖ := by
    have := Set.mem_iInter₂.mp hc₀ (c, ‖a - algebraMap C N c‖) ⟨c, rfl⟩
    rwa [Metric.mem_closedBall, dist_eq_norm] at this
  calc ‖a - algebraMap C N c₀‖ = ‖(a - algebraMap C N c) + algebraMap C N (c - c₀)‖ := by
        rw [map_sub]; congr 1; ring
    _ ≤ max ‖a - algebraMap C N c‖ ‖algebraMap C N (c - c₀)‖ := IsUltrametricDist.norm_add_le_max _ _
    _ ≤ ‖a - algebraMap C N c‖ := by
        rw [norm_algebraMap']; refine max_le le_rfl ?_; rw [norm_sub_rev]; exact h1

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DiskConnectedness
