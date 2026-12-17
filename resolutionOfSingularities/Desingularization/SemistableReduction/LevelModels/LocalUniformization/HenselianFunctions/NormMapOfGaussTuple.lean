import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HomogeneousEvalNorm
open IntermediateField MvPolynomial Set Filter Topology
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple
namespace PushedEmbedding
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem apply_comp_of_isHenselianFunctionWithResidue [CompleteSpace Ω] [IsAlgClosed Ω] {A : Type u} [CommRing A] {I : Ideal A}
    {f : (A →+* Ω) → Ω} {a₀ : A} (hf : IsHenselianFunctionWithResidue I f a₀) (j : Ω →+* Ω) (hj : ∀ z, ‖j z‖ = ‖z‖)
    (π : A →+* Ω) (hπ : IsAdmissiblePoint I π) : f (j.comp π) = j (f π) := by
  obtain ⟨P, z, -, hz⟩ := hf
  obtain ⟨y, hy, -⟩ := henselianFunction_properties.1 A Ω I P π hπ
  have hπ' : IsAdmissiblePoint I (j.comp π) := ⟨fun a => by rw [RingHom.comp_apply, hj]; exact hπ.1 a,
    fun a ha => by rw [RingHom.comp_apply, hj]; exact hπ.2 a ha⟩
  have hy' : P.IsHenselSolution (j.comp π) (j ∘ y) := ⟨fun i => by rw [← eval₂_comp_left, hy.1 i, map_zero],
    fun i => by rw [Function.comp_apply, RingHom.comp_apply, ← map_sub, hj]; exact hy.2 i⟩
  rw [hz _ hπ' _ hy', hz _ hπ _ hy, eval₂_comp_left]

theorem norm_map_eq_of_isGaussTuple {L : IntermediateField k Ω} {m : ℕ} {b b' : Fin m → Ω} {ρ : Fin m → ℝ≥0}
    (hG : IsGaussTuple (normValuation Ω) L.val b ρ) (χ : adjoinParams L b →ₐ[k] Ω)
    (hχL : ∀ x : L, ‖χ (IntermediateField.inclusion le_sup_left x)‖ = ‖(x : Ω)‖)
    (hχb : ∀ i, χ ⟨b i, mem_adjoinParams L b i⟩ = b' i)
    (hG' : IsGaussTuple (normValuation Ω) (χ.comp (IntermediateField.inclusion le_sup_left)) b' ρ) :
    ∀ x, ‖χ x‖ = ‖(x : Ω)‖ := by
  have hpoly : ∀ p, ‖χ (evalTupleHom le_sup_left (mem_adjoinParams L b) p)‖ =
      ‖((evalTupleHom le_sup_left (mem_adjoinParams L b) p : adjoinParams L b) : Ω)‖ := by
    intro p
    rw [apply_evalTupleHom, coe_evalTupleHom]
    simp only [hχb]
    apply le_antisymm
    · exact norm_eval₂_le_of_norm_eq (norm_le_norm_eval₂_of_isGaussTuple hG').1 hG (fun c => hχL c) p
    · exact norm_eval₂_le_of_norm_eq (norm_le_norm_eval₂_of_isGaussTuple hG).1 hG' (fun c => (hχL c).symm) p
  intro x
  obtain ⟨p, q, rfl⟩ := exists_eq_evalTupleHom_div le_sup_left (mem_adjoinParams L b) le_rfl x
  rw [map_div₀, norm_div, hpoly, hpoly, IntermediateField.coe_div, norm_div]

theorem norm_sub_le_mul_of_mem_closure {j : Ω →+* Ω} (hj : ∀ z, ‖j z‖ = ‖z‖) {θ : ℝ} {S : Set Ω}
    (hS : ∀ x ∈ S, ‖j x - x‖ ≤ θ * ‖x‖) : ∀ x ∈ closure S, ‖j x - x‖ ≤ θ * ‖x‖ := by
  have hc : Continuous j := AddMonoidHomClass.continuous_of_bound j 1 fun x => by rw [hj, one_mul]
  have hcl : IsClosed {x | ‖j x - x‖ ≤ θ * ‖x‖} :=
    isClosed_le ((hc.sub continuous_id).norm) (continuous_const.mul continuous_norm)
  have hsub : S ⊆ {x | ‖j x - x‖ ≤ θ * ‖x‖} := by
    intro x hx
    exact hS x hx
  exact fun x hx => closure_minimal hsub hcl hx

end PushedEmbedding
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
