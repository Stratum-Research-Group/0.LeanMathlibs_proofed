import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MonomialGeneratorsAtBoundary.MoveLiftPredicates
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.UntiltFields.LiftUniqueness
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.MoveLifts

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

universe u

theorem moveLiftUnique_of_formalEtaleLiftUnique {O : Type u} [CommRing O] {p : ℕ} [Fact p.Prime] [CharP O p] [PerfectRing O p]
    (V : PerfectCompleteValuation p O) (hFE : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FormalEtaleLiftUnique.{u} p) : MoveLiftUnique V := by
  intro nB SB _ CB N jB j₁ j₂ β h₁ h₂
  obtain ⟨⟨ϖ₁, hv₁, hc₁⟩, ht₁⟩ := h₁
  obtain ⟨⟨ϖ₂, hv₂, hc₂⟩, ht₂⟩ := h₂
  obtain ⟨ϖ, h0, h1, hdvd⟩ := Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TorsorLiftUniqueness.CommonDivisor.exists_common_divisor_of_valuation_lt_one V (Finset.univ : Finset (Fin 2)) ![ϖ₁, ϖ₂]
    (fun i _ => by fin_cases i <;> simpa)
  set I : Ideal (WittVector p O) :=
    Ideal.span ({(p : WittVector p O), WittVector.teichmuller p ϖ} : Set (WittVector p O)) with hI
  have hsub : ∀ ϖ' : O, ϖ ∣ ϖ' →
      Ideal.span ({(p : WittVector p O), WittVector.teichmuller p ϖ'} : Set (WittVector p O)) ≤ I := by
    intro ϖ' ⟨c, hc⟩
    rw [Ideal.span_le]
    intro x hx
    rcases hx with rfl | hx
    · exact Ideal.subset_span (by simp)
    · rw [Set.mem_singleton_iff] at hx
      rw [hx, hc, map_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
  have hC : IsAdicComplete I (WittVector p O) := FormallyEtaleAdicLift.isAdicComplete_span_p_teichmuller V (wittIsAdicComplete V) ϖ h0 h1
  have hT : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FormalEtaleTarget p I I := by
    refine ⟨by rw [hI]; exact Submodule.fg_span (Set.toFinite _), hC, ⟨1, ?_⟩, le_rfl, ?_⟩
    · rw [pow_one]; exact Ideal.subset_span (by simp)
    · show ⨅ m : ℕ, (I ⊔ I ^ m) = I
      exact le_antisymm ((iInf_le _ 1).trans (by rw [pow_one, sup_idem])) (le_iInf fun m => le_sup_left)
  refine hFE SB nB CB.coord CB.fpair (WittVector p O) I I hT j₁ j₂ (fun i => by rw [ht₁ i, ht₂ i]) (fun s => ?_)
  have e : j₁ s - j₂ s = (j₁ s - jB s) - (j₂ s - jB s) := by ring
  rw [e]
  exact I.sub_mem (hsub ϖ₁ (hdvd 0 (Finset.mem_univ _)) (hc₁ s)) (hsub ϖ₂ (hdvd 1 (Finset.mem_univ _)) (hc₂ s))

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.MoveLifts
