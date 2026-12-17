import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ScaledCoeffBound
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace FlowRingFormIffBallForm
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L)

theorem normValuation_le_iff (a b : Ω) : normValuation Ω a ≤ normValuation Ω b ↔ ‖a‖ ≤ ‖b‖ := by
  rw [normValuation_apply, normValuation_apply, ← NNReal.coe_le_coe, coe_nnnorm, coe_nnnorm]

theorem ring_le_of_isToricRefinement {C' : ValuationChart (normValuation Ω) L} (h : IsToricRefinement C C') : C.R ≤ C'.R := h.1.1.1

theorem exists_isToricRefinement_div_mem_ring (hMonomialOfConstantNormOnBall : MonomialOfConstantNormOnBall k Ω (normValuation Ω)) {ι : Type*} [Fintype ι] (g : ι → ℕ → C.R) (γ : ι → k)
    (hγ : ∀ j, γ j ≠ 0) (a : ι → Fin C.r → ℤ)
    (hg : ∀ j π, IsInUnitBall (normValuation Ω) C.R C.x π → ∀ e, ‖π (g j e)‖ ≤ ‖algebraMap k Ω (γ j) * laurentMonomial C.x (a j)‖)
    (hE : ∀ j, ∃ E : ℕ, ∀ e, E ≤ e → (g j e : Ω) / (algebraMap k Ω (γ j) * laurentMonomial C.x (a j)) ∈ C.R) :
    ∃ C' : ValuationChart (normValuation Ω) L, IsToricRefinement C C' ∧ ∀ j e, (g j e : Ω) / (algebraMap k Ω (γ j) * laurentMonomial C.x (a j)) ∈ C'.R := by
  classical
  choose E hEj using hE
  let s₂ : Finset (C.R × k × (Fin C.r → ℤ)) :=
    Finset.univ.biUnion (fun j => (Finset.range (E j)).image (fun e => (g j e, γ j, a j)))
  obtain ⟨C', hT, -, hdiv⟩ := hMonomialOfConstantNormOnBall L C ∅ s₂ (by simp) (by
    intro p hp
    simp only [s₂, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at hp
    obtain ⟨j, e, -, rfl⟩ := hp
    exact ⟨hγ j, fun π hπ => by rw [normValuation_le_iff]; exact hg j π hπ e⟩)
  refine ⟨C', hT, fun j e => ?_⟩
  have hle := ring_le_of_isToricRefinement C hT
  rcases Nat.lt_or_ge e (E j) with he | he
  · exact hdiv (g j e, γ j, a j) (by
      simp only [s₂, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨j, e, Finset.mem_range.2 he, rfl⟩)
  · exact hle (hEj j e he)

end FlowRingFormIffBallForm
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
