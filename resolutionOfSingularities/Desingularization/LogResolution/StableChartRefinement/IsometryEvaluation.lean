import Desingularization.LogResolution.StableChartRefinement.GaussTupleOverNormIdentity
open IntermediateField MvPolynomial Set Filter Topology
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussTupleAppend
namespace PushedPoint
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem apply_comp_eq_of_isometry [CompleteSpace Ω] [IsAlgClosed Ω] {A : Type u} [CommRing A] {gA : Subring A} {I : Ideal A}
    {f : (A →+* Ω) → Ω} {a₀ : A} (hf : IsPresentedFunctionWithResidue gA I f a₀) (j : Ω →+* Ω) (hj : ∀ z, ‖j z‖ = ‖z‖)
    (π : A →+* Ω) (hπ : Desingularization.HenselianFunctions.IsAdmissible I π) : f (j.comp π) = j (f π) :=
  IsPresentedFunction.comp_isometry hf j hj π hπ

theorem norm_apply_eq_of_isGaussTuple {L : IntermediateField k Ω} {m : ℕ} {b b' : Fin m → Ω} {ρ : Fin m → ℝ≥0}
    (hG : IsGaussTuple (normValuation Ω) L.val b ρ) (χ : adjoinTuple L b →ₐ[k] Ω)
    (hχL : ∀ x : L, ‖χ (IntermediateField.inclusion le_sup_left x)‖ = ‖(x : Ω)‖)
    (hχb : ∀ i, χ ⟨b i, mem_adjoinTuple L b i⟩ = b' i)
    (hG' : IsGaussTuple (normValuation Ω) (χ.comp (IntermediateField.inclusion le_sup_left)) b' ρ) :
    ∀ x, ‖χ x‖ = ‖(x : Ω)‖ := by
  have hpoly : ∀ p, ‖χ (evalTupleHom le_sup_left (mem_adjoinTuple L b) p)‖ =
      ‖((evalTupleHom le_sup_left (mem_adjoinTuple L b) p : adjoinTuple L b) : Ω)‖ := by
    intro p
    rw [map_evalTupleHom, coe_evalTupleHom]
    simp only [hχb]
    apply le_antisymm
    · exact norm_eval₂_le_of_isGaussTuple (norm_eq_and_le_of_isGaussTuple hG').1 hG (fun c => hχL c) p
    · exact norm_eval₂_le_of_isGaussTuple (norm_eq_and_le_of_isGaussTuple hG).1 hG' (fun c => (hχL c).symm) p
  intro x
  obtain ⟨p, q, rfl⟩ := exists_eq_evalTupleHom_div le_sup_left (mem_adjoinTuple L b) le_rfl x
  rw [map_div₀, norm_div, hpoly, hpoly, IntermediateField.coe_div, norm_div]

theorem norm_sub_le_of_mem_closure {j : Ω →+* Ω} (hj : ∀ z, ‖j z‖ = ‖z‖) {θ : ℝ} {S : Set Ω}
    (hS : ∀ x ∈ S, ‖j x - x‖ ≤ θ * ‖x‖) : ∀ x ∈ closure S, ‖j x - x‖ ≤ θ * ‖x‖ := by
  have hc : Continuous j := AddMonoidHomClass.continuous_of_bound j 1 fun x => by rw [hj, one_mul]
  have hcl : IsClosed {x | ‖j x - x‖ ≤ θ * ‖x‖} :=
    isClosed_le ((hc.sub continuous_id).norm) (continuous_const.mul continuous_norm)
  intro x hx
  exact closure_minimal (by intro y hy; exact hS y hy) hcl hx

end PushedPoint
end Desingularization.LogResolution.PushedBall
