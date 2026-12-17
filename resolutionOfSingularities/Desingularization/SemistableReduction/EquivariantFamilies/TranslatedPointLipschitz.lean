import Desingularization.SemistableReduction.EquivariantFamilies.RootUniqueness
import Desingularization.SemistableReduction.ChartsOfValuations.EpsilonNearness
open Polynomial Filter Topology Set
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.EquivariantActions.TranslatedPoint
open Desingularization.SemistableReduction.LocalMonomialization

section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} [IsAlgClosed Ω]

theorem ne_zero_of_isMonomial (C' : MonomialChart (FormalFlows.normValuation Ω) K) {b : Ω} (h : C'.IsMonomial b) : b ≠ 0 := by
  obtain ⟨e, -, he, a, rfl⟩ := h
  have he0 : e ≠ 0 := by rintro rfl; simp at he
  exact mul_ne_zero he0 (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (C'.valIndep.1 i))

theorem apply_eq_apply_of_mem_localRing (C' : MonomialChart (FormalFlows.normValuation Ω) K) {ϑ : Ω} {G' : Polynomial (MvPolynomial C'.CoordinateIndex k)}
    (hstd' : C'.IsStandardEtale ϑ G') (Q₁ Q₂ : K →ₐ[k] Ω)
    (ht : ∀ i, Q₁ ⟨C'.coordinates i, mem_of_mem_localRing C' (coordinates_mem_localRing C' i)⟩ = Q₂ ⟨C'.coordinates i, mem_of_mem_localRing C' (coordinates_mem_localRing C' i)⟩)
    (hϑ : Q₁ ⟨ϑ, mem_of_mem_localRing C' (mem_localRing_of_isStandardEtale hstd')⟩ = Q₂ ⟨ϑ, mem_of_mem_localRing C' (mem_localRing_of_isStandardEtale hstd')⟩)
    {f : Ω} (hf : f ∈ C'.R) : Q₁ ⟨f, mem_of_mem_localRing C' hf⟩ = Q₂ ⟨f, mem_of_mem_localRing C' hf⟩ := by
  have hadj : ∀ x (hx : x ∈ Algebra.adjoin k (insert ϑ (Set.range C'.coordinates))),
      Q₁ ⟨x, mem_of_mem_localRing C' (adjoin_insert_coordinates_le_localRing hstd' hx)⟩ = Q₂ ⟨x, mem_of_mem_localRing C' (adjoin_insert_coordinates_le_localRing hstd' hx)⟩ := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with rfl | ⟨i, rfl⟩
      · exact hϑ
      · exact ht i
    | algebraMap c =>
      have e : (⟨algebraMap k Ω c, mem_of_mem_localRing C' (adjoin_insert_coordinates_le_localRing hstd' (Subalgebra.algebraMap_mem _ c))⟩ : K) =
        algebraMap k K c := rfl
      rw [e, AlgHom.commutes, AlgHom.commutes]
    | add x y hx hy ihx ihy =>
      have e : (⟨x + y, mem_of_mem_localRing C' (adjoin_insert_coordinates_le_localRing hstd' (add_mem hx hy))⟩ : K) =
        ⟨x, mem_of_mem_localRing C' (adjoin_insert_coordinates_le_localRing hstd' hx)⟩ + ⟨y, mem_of_mem_localRing C' (adjoin_insert_coordinates_le_localRing hstd' hy)⟩ := rfl
      rw [e, map_add, map_add, ihx, ihy]
    | mul x y hx hy ihx ihy =>
      have e : (⟨x * y, mem_of_mem_localRing C' (adjoin_insert_coordinates_le_localRing hstd' (mul_mem hx hy))⟩ : K) =
        ⟨x, mem_of_mem_localRing C' (adjoin_insert_coordinates_le_localRing hstd' hx)⟩ * ⟨y, mem_of_mem_localRing C' (adjoin_insert_coordinates_le_localRing hstd' hy)⟩ := rfl
      rw [e, map_mul, map_mul, ihx, ihy]
  have hf' := hf
  rw [hstd'.2.2.2.2] at hf'
  obtain ⟨g, hg, h, hh, -, rfl⟩ := hf'
  have e : (⟨g / h, mem_of_mem_localRing C' hf⟩ : K) =
      ⟨g, mem_of_mem_localRing C' (adjoin_insert_coordinates_le_localRing hstd' hg)⟩ / ⟨h, mem_of_mem_localRing C' (adjoin_insert_coordinates_le_localRing hstd' hh)⟩ := rfl
  rw [e, map_div₀, map_div₀, hadj g hg, hadj h hh]

variable {C : MonomialChart (FormalFlows.normValuation Ω) K} {j : Fin C.c} {θ : Ω} {G : Polynomial (MvPolynomial C.CoordinateIndex k)}

theorem eventually_norm_translatedPoint_sub_le_mul_norm (hS : Charts.ExistsUniquePointOfCoordinates k Ω (FormalFlows.normValuation Ω)) (htriv : ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1)
    (hstd : C.IsStandardEtale θ G) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) {u : Ω} (hu : IsGaussPoint K u r)
    {θ₀ θ' : ℝ} (hθ : θ₀ < θ') (n : C.R) (hn : ‖translatedPoint C hS j u n - n‖ ≤ θ₀ * ‖(n : Ω)‖) :
    ∀ᶠ s in 𝓝 r, ∀ b : Ω, ‖b‖ ≤ s → ‖translatedPoint C hS j b n - n‖ ≤ θ' * ‖(n : Ω)‖ := by
  by_cases h0 : (n : Ω) = 0
  · have : n = 0 := Subtype.ext h0
    exact Eventually.of_forall fun s b _ => by rw [this]; simp
  have hnp : 0 < ‖(n : Ω)‖ := norm_pos_iff.2 h0
  exact eventually_norm_translatedPoint_sub_le hS htriv hstd hr0 hr hu n (hn.trans_lt (mul_lt_mul_of_pos_right hθ hnp))

end
end Desingularization.SemistableReduction.EquivariantActions.TranslatedPoint
