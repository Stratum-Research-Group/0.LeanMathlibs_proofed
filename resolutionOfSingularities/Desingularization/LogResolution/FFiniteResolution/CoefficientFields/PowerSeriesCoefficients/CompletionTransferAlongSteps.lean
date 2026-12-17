import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.StepCompletionInclusions
open scoped NNReal IntermediateField

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
namespace StepUnitCompletion

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.StepCompletionInclusions

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
variable {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

private theorem u_mem_adicCompletion_of_isExchangeStepFull {σ σ' : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ} (rc : StepRecord p w σ.toUniformizationState)
    (h : IsExchangeStepFull p w σ σ' rc) : σ.U ∈ adicCompletion w σ'.centerSubring := by
  obtain ⟨_, _, hSpS, _, _, _, _, _, _, hb0, _, _, ⟨_, hcS⟩, ⟨_, hbS⟩, _, hlet⟩ := h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hT, _⟩ := hlet
  have hTR : (σ.U - rc.c) / rc.b ∈ adicCompletion w σ'.centerSubring :=
    AdicCompletionMembership.mem_adicCompletion_of_mem _ _ (MonomialCompletionOfClosure.mem_centerRing_of_mem_ambientSubring hT)
  have e : σ.U = rc.c + rc.b * ((σ.U - rc.c) / rc.b) := by field_simp; ring
  rw [e]
  exact AdicCompletionMembership.add_mem_adicCompletion w _ (hSpS hcS) (mul_mem_adicCompletion w _ (hSpS hbS) hTR)

private theorem u_mem_adicCompletion_of_isRamifiedStepFull {σ σ' : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ} (rc : StepRecord p w σ.toUniformizationState)
    (h : IsRamifiedStepFull p w σ σ' rc) : σ.U ∈ adicCompletion w σ'.centerSubring := by
  obtain ⟨_, _, hSpS, _, _, _, _, _, _, ⟨_, hcS⟩, _, _, _, hζ1, _, _, _, _, _, hUc, _, _, _, _, _, _, _, _, _, _,
    S1, _, _, ⟨hbdr, _⟩, _, hff, hft⟩ := h
  have key : (rc.ζ ∈ σ'.centerSubring) ∧ (S1.ambientSubring : Set Ω) ⊆ adicCompletion w σ'.centerSubring := by
    cases hfold : rc.fold
    · obtain ⟨_, hc2, _, _, _, hS1sub, _, _, _, _, hU'⟩ := hff hfold
      refine ⟨?_, fun f hf => AdicCompletionMembership.mem_adicCompletion_of_mem _ _ (MonomialCompletionOfClosure.mem_centerRing_of_mem_ambientSubring (hS1sub hf))⟩
      have e : rc.ζ = σ'.U + rc.c2 := by rw [hU']; ring
      rw [e]
      exact Subring.add_mem _ (MonomialCompletionOfClosure.U_mem_centerRing σ'.toUniformizationState) (MonomialCompletionOfClosure.mem_centerRing_of_mem_ambientSubring hc2)
    · obtain ⟨S1p, _, hRef1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hS1pH, _, _, _, _, _, hζch, _⟩ :=
        hft hfold
      exact ⟨MonomialCompletionOfClosure.mem_centerRing_of_mem_ambientSubring hζch, (ambientSubring_subset_of_isDenRefinement hRef1.1).trans hS1pH⟩
  obtain ⟨hζR, hS1R⟩ := key
  have hζi : rc.ζ⁻¹ ∈ σ'.centerSubring := inv_mem_centerRing_of_valuation_eq_one σ'.toUniformizationState ⟨_, hζR⟩ hζ1
  have hxn : ∀ k, rc.xn k ∈ adicCompletion w σ'.centerSubring := by
    intro k
    have hk : rc.xn k ∈ Set.range (S1.boundary p w) := by rw [hbdr]; exact ⟨k, rfl⟩
    obtain ⟨i, hi⟩ := hk
    rw [← hi]
    exact hS1R (Subalgebra.mem_map.mpr ⟨((S1.x i : S1.S) : rc.l1), (S1.x i).2, rfl⟩)
  obtain ⟨A, B, _, hAB⟩ := hUc
  have hD : σ.U - rc.c ∈ adicCompletion w σ'.centerSubring := by
    rw [hAB]
    exact mul_mem_adicCompletion w _ (prod_mem_adicCompletion w _ _ _ fun k _ => pow_mem_adicCompletion w _ (hxn k) _)
      (zpow_mem_adicCompletion w _ (AdicCompletionMembership.mem_adicCompletion_of_mem _ _ hζR) (AdicCompletionMembership.mem_adicCompletion_of_mem _ _ hζi) B)
  have := AdicCompletionMembership.add_mem_adicCompletion w _ (hSpS hcS) hD
  rwa [add_sub_cancel] at this

end StepUnitCompletion

variable (p : ℕ) [Fact p.Prime]

theorem coord_mem_next_completion : CoordMemNextCompletion.{u} p := by
  intro Ω _ _ _ w hw κ₀ K₀ n r₀ d₀ ψ hψ hE σ σ' rc hrel
  rcases hrel with h | h
  · exact StepUnitCompletion.u_mem_adicCompletion_of_isRamifiedStepFull rc h
  · exact StepUnitCompletion.u_mem_adicCompletion_of_isExchangeStepFull rc h

theorem monomials_transfer_along_step : MonomialsTransferAlongStep.{u} p := monomialsTransferAlongStep_of_coordMemNextCompletion (coord_mem_next_completion p)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
