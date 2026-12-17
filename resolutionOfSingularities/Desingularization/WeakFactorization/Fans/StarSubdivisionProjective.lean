import Desingularization.WeakFactorization.StarSubdivision.ConvexPerturbation
import Desingularization.WeakFactorization.Fans.Covering.FullCones
import Desingularization.WeakFactorization.Fans.StepProperties
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans
open Desingularization.WeakFactorization Desingularization.WeakFactorization.StarSubdivision

private theorem starSubdivision_projective_uniform_eps {α : Type*} (s : Finset α) (P : α → ℚ → Prop)
    (h : ∀ a ∈ s, ∃ ε₀ > 0, ∀ ε : ℚ, 0 < ε → ε ≤ ε₀ → P a ε) :
    ∃ ε₀ > 0, ∀ ε : ℚ, 0 < ε → ε ≤ ε₀ → ∀ a ∈ s, P a ε := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun _ _ _ a ha => by simp at ha⟩
  | insert a s ha ih =>
    obtain ⟨ε₁, hε₁, h₁⟩ := h a (Finset.mem_insert_self a s)
    obtain ⟨ε₂, hε₂, h₂⟩ := ih (fun b hb => h b (Finset.mem_insert_of_mem hb))
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε hle b hb => ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact h₁ ε hε (hle.trans (min_le_left _ _))
    · exact h₂ ε hε (hle.trans (min_le_right _ _)) b hb

theorem starSubdivision_projective : StarSubdivisionPreservesProjective := by
  intro m Δ₀ A C τ hA hAp hC
  refine ⟨StarSubdivision.refines_of_isStar hA hC, ?_⟩
  obtain ⟨ψ, hψ⟩ := hAp
  have hcov : StarSubdivision.FullConesCover Δ₀ A := fun σ₀ h0 x hx =>
    Covering.exists_cone_of_refines hA h0 hx
  have key : ∀ p ∈ Δ₀.cones ×ˢ C.cones, ∃ ε₀ > 0, ∀ ε : ℚ, 0 < ε → ε ≤ ε₀ →
      (rationalCone p.2 ⊆ rationalCone p.1 → p.2.card = p.1.card →
        ∃ ℓ : (Fin m → ℚ) →ₗ[ℚ] ℚ, ∀ x ∈ rationalCone p.1,
          ψ x + ε * StarSubdivision.starFunction A τ x ≤ ℓ x ∧
            (ψ x + ε * StarSubdivision.starFunction A τ x = ℓ x ↔ x ∈ rationalCone p.2)) := by
    intro p hp
    obtain ⟨h0, hσ⟩ := Finset.mem_product.mp hp
    by_cases hs : rationalCone p.2 ⊆ rationalCone p.1
    · by_cases hc : p.2.card = p.1.card
      · obtain ⟨ε₁, hε₁, h₁⟩ :=
          StarSubdivision.exists_strictly_convex_perturbation hA hC hcov hψ h0 hσ hs hc
        exact ⟨ε₁, hε₁, fun ε hε hle _ _ => h₁ ε hε hle⟩
      · exact ⟨1, one_pos, fun _ _ _ _ hc' => absurd hc' hc⟩
    · exact ⟨1, one_pos, fun _ _ _ hs' => absurd hs' hs⟩
  obtain ⟨ε₀, hε₀, hall⟩ := starSubdivision_projective_uniform_eps _ _ key
  refine ⟨fun x => ψ x + ε₀ * StarSubdivision.starFunction A τ x, fun σ₀ h0 σ hσ hs hc => ?_⟩
  exact hall ε₀ hε₀ le_rfl (σ₀, σ) (Finset.mem_product.mpr ⟨h0, hσ⟩) hs hc

end Desingularization.WeakFactorization.Fans
