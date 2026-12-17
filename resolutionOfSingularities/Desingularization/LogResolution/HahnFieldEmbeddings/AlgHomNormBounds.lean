import Desingularization.LogResolution.StableChartRefinement.StabilityProperties
import Desingularization.HenselianFunctions.HenselianFunctionAxioms
import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionTateExpansion
import Desingularization.LogResolution.StableChartRefinement.UniformNormBound
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions
namespace LocalHenselizationCharts
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

theorem norm_algHom_le_max {S : Subalgebra k Ω} (π : S →ₐ[k] Ω) (hπ : ∀ f : S, ‖π f - f‖ < 1) (f : S) :
    ‖π f‖ ≤ max ‖π f - f‖ ‖(f : Ω)‖ := by
  have h : π f = (π f - (f : Ω)) + (f : Ω) := by rw [sub_add_cancel]
  rw [h]
  exact IsUltrametricDist.norm_add_le_max _ _ |>.trans_eq (by rw [← h])

theorem norm_algHom_le_one {S : Subalgebra k Ω} (π : S →ₐ[k] Ω) (hπ : ∀ f : S, ‖π f - f‖ < 1) (f : S)
    (hf : ‖(f : Ω)‖ ≤ 1) : ‖π f‖ ≤ 1 :=
  le_trans (norm_algHom_le_max π hπ f) (max_le (le_of_lt (hπ f)) hf)

theorem norm_algHom_lt_one {S : Subalgebra k Ω} (π : S →ₐ[k] Ω) (hπ : ∀ f : S, ‖π f - f‖ < 1) (f : S)
    (hf : ‖(f : Ω)‖ < 1) : ‖π f‖ < 1 :=
  lt_of_le_of_lt (norm_algHom_le_max π hπ f) (max_lt (hπ f) hf)

theorem isPresentedFunctionWithResidue_comm_algHom [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.LogResolution.IsPerfectPrimeField k] {L : IntermediateField k Ω}
    (C : ValuationChart (normValuation Ω) L) (hG : C.IsCenterOfFiniteType κg) (hT : IsFull (normValuation Ω) L) (S : Subalgebra k Ω) (hS : (S : Set Ω) = localHenselization κg (normValuation Ω) C.R)
    {A : Type u} [CommRing A] {gA : Subring A} (I : Ideal A) (F : (A →+* Ω) → Ω) (a₀ : A) (hF : IsPresentedFunctionWithResidue gA I F a₀)
    (σ : A →+* S) (hσ : Desingularization.HenselianFunctions.IsAdmissible I ((S.val : S →+* Ω).comp σ))
    (hl : IsGround gA → ∃ ι : gA →+* κg, Function.Surjective ι ∧ ∀ c : gA, ‖(σ c : Ω) - ι c‖ < 1)
    (π : S →ₐ[k] Ω) (hπ : ∀ f : S, ‖π f - f‖ < 1) :
    ∃ z : S, (z : Ω) = F ((S.val : S →+* Ω).comp σ) ∧ F ((π : S →+* Ω).comp σ) = π z := by
  obtain ⟨z, h1, h2⟩ := LocalHenselizationNorms.exists_presentedFunction_comp_eq_apply C hG hT S hS hF σ hσ.2 hl
  obtain ⟨⟨S', hS', -, hle, -⟩, -⟩ := HahnFieldRefinements.chartHenselizationClosed (fun c hc => NNReal.eq (norm_algebraMap_eq_one_of_ne_zero c hc)) κg L C hG
  have hb : ∀ f : S, ‖(f : Ω)‖ ≤ 1 := fun f =>
    NNReal.coe_le_one.2 (hle f (by rw [← SetLike.mem_coe, hS', ← hS]; exact f.2))
  exact ⟨z, h1, h2 _ fun f => ⟨norm_algHom_le_one π hπ f (hb f), norm_algHom_lt_one π hπ f⟩⟩

end LocalHenselizationCharts
end Desingularization.LogResolution.AdditiveWords
