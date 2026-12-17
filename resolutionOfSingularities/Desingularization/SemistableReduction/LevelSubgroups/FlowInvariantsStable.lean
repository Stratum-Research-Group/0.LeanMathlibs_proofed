import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelSubgroups.InducedActionApproximation
universe u
namespace Desingularization.SemistableReduction.AnalyticFrames
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AnalyticFrames.HasseTaylorFlow

theorem flowInvariantsStable_of_existsResidueTransitionMatrix {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hU : ExistsResidueTransitionMatrix k p) : FlowInvariantsStable k p := by
  intro K P _ _ _ _ _ _ v η j U hv B N CC h H σ hCC hiso hact hβ
  obtain ⟨E, _, red, φ₁, -, -, ⟨ub, -, -, hact'⟩, -⟩ := hU K P v η j U hv
  obtain ⟨φ₂, Θ, -, -, hT, -, hΘint, -, hΘ⟩ := hact' h H σ hiso hact
  intro y hyCC hy1
  have hyd : ∀ n, 0 < n → n < p ^ N → PowerSeries.coeff n (B.ψ y) = 0 := by
    have hm : (y : P) ∈ B.flowInvariants N := by rw [← hCC]; exact hyCC
    obtain ⟨y', hy', hd⟩ := hm
    have : y = y' := Subtype.ext hy'
    subst this
    exact hd
  obtain ⟨s, c, m, hcm, hlt⟩ := exists_sum_norm_sub_lt_one_of_isInducedAction U B H hT Θ hΘint hact hiso hβ hΘ N y hyd hy1
  refine ⟨s.card, fun i => c (s.equivFin.symm i), fun i => m (s.equivFin.symm i),
    fun i => ⟨(hcm _).1, ?_, (hcm _).2.2⟩, ?_⟩
  · rw [← SetLike.mem_coe, hCC]
    exact ⟨_, rfl, (hcm _).2.1⟩
  · have e : ∑ i, U.jO (c (s.equivFin.symm i)) * U.jA (m (s.equivFin.symm i)) =
        ∑ β ∈ s, U.jO (c β) * U.jA (m β) := by
      rw [← Finset.sum_coe_sort s]
      exact s.equivFin.symm.sum_comp (fun x : s => U.jO (c x) * U.jA (m x))
    rw [e]
    exact hlt

end Desingularization.SemistableReduction.AnalyticFrames
