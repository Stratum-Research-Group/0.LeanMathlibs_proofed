import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.InvariantHenselization
import Desingularization.LogResolution.StableChartRefinement.PresentedFunction
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace CompatibleAutomorphisms
noncomputable section

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

theorem exists_mem_map_presentedFunction_eq [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.LogResolution.IsPerfectPrimeField k] {L : IntermediateField k Ω}
    (C : ValuationChart (normValuation Ω) L) (hG : C.IsCenterOfFiniteType κg) (hT : IsFull (normValuation Ω) L) (S : Subalgebra k Ω) (hS : (S : Set Ω) = localHenselization κg (normValuation Ω) C.R)
    (σ : S →ₐ[k] Ω) (hσ : IsCentredPoint S ![] σ) {A : Type u} [CommRing A] {gA : Subring A} {I : Ideal A} {F : (A →+* Ω) → Ω} {a₀ : A}
    (hF : IsPresentedFunctionWithResidue gA I F a₀) (ψ : A →+* S) (hψ : Desingularization.HenselianFunctions.IsAdmissible I ((S.val : S →+* Ω).comp ψ))
    (hl : IsGround gA → ∃ ι : gA →+* κg, Function.Surjective ι ∧ ∃ ρ : ℝ, ρ < 1 ∧ ∀ c : gA, ‖(ψ c : Ω) - (ι c : Ω)‖ ≤ ρ) :
    ∃ h : F ((S.val : S →+* Ω).comp ψ) ∈ S, σ ⟨_, h⟩ = F ((σ : S →+* Ω).comp ψ) :=
  presentedFunction_mem_and_point_apply_eq C hG hT S hS σ hσ.1 hF ψ hψ.2 hl

theorem exists_surjective_groundPolynomial_near {L : Type u} [Field L] {γ : Subfield L} {R : Subring L} {e : ℕ} {κ' : Subfield Ω}
    (χ : MvPolynomial (Fin e) R →+* Ω) (h1 : ∀ r : R, (r : L) ∈ γ → χ (MvPolynomial.C r) ∈ κ')
    (h2 : ∀ z ∈ κ', ∃ r : R, (r : L) ∈ γ ∧ χ (MvPolynomial.C r) = z) :
    ∃ ι : groundPolynomial γ R e →+* κ', Function.Surjective ι ∧ ∃ ρ : ℝ, ρ < 1 ∧ ∀ c : groundPolynomial γ R e, ‖χ c - (ι c : Ω)‖ ≤ ρ := by
  refine ⟨(χ.comp (groundPolynomial γ R e).subtype).codRestrict κ' (by rintro ⟨_, r, hr, rfl⟩; exact h1 r hr), fun z => ?_,
    0, one_pos, fun c => by simp⟩
  obtain ⟨r, hr, e⟩ := h2 z z.2
  exact ⟨⟨_, r, hr, rfl⟩, Subtype.ext e⟩

end
end CompatibleAutomorphisms
end ChartDynamics
end Desingularization.LogResolution.PushedBall
