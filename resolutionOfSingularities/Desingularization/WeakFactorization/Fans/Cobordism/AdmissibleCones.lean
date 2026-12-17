import Desingularization.WeakFactorization.Fans.Cobordism.RationalProjection
import Desingularization.WeakFactorization.Fans.Cobordism.Hypotheses
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans.Cobordism
open Desingularization.WeakFactorization Desingularization.WeakFactorization.Fans

theorem conesOverAreAdmissible : ConesOverAreAdmissible := by
  intro m Δ₀ Δ' ψ _hyp σ hσ σ₀ hσ₀ hproj
  obtain ⟨σ₁, P, Q, hadm, rfl⟩ := mem_cobordismCones_iff'.mp hσ
  obtain ⟨hσ₁, hPσ₁, hQ, _hQσ₁, hlex⟩ := hadm
  have hproj' : ∀ v ∈ P.image lowerVertex ∪ Q.image (upperVertex Δ₀ Δ' ψ),
      projRat (toRatVec v) ∈ rationalCone σ₀ := fun v hv =>
    hproj ⟨toRatVec v, toRatVec_mem_cone' hv, rfl⟩
  have hQσ₀ : ∀ w ∈ Q, toRatVec w ∈ rationalCone σ₀ := by
    intro w hw
    have := hproj' (upperVertex Δ₀ Δ' ψ w)
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw))
    simpa using this
  refine ⟨P, Q, ⟨hσ₀, ?_, hQ, cone_subset_cone_of_forall hQσ₀, ?_⟩, rfl⟩
  · intro p hp
    have h := hproj' (lowerVertex p) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp))
    rw [projRat_toRatVec_lowerVertex] at h
    exact mem_of_toRatVec_mem_cone Δ₀ hσ₀ hσ₁ (hPσ₁ hp) h
  · intro p hp
    apply cone_subset_cone_of_forall
    intro w hw
    have h1 : toRatVec w ∈ rationalCone (lexAbove σ₁ p) := hlex p hp (toRatVec_mem_cone' hw)
    have h2 : toRatVec w ∈ rationalCone (lexAbove σ₁ p ∩ σ₀) := by
      rw [← Δ₀.cone_inter _ (lexAbove_mem_cones' hσ₁ p) _ hσ₀]
      exact ⟨h1, hQσ₀ w hw⟩
    refine cone_mono' ?_ h2
    intro v hv
    rw [Finset.mem_inter] at hv
    have hv1 := hv.1
    simp only [lexAbove, Finset.mem_filter] at hv1 ⊢
    exact ⟨hv.2, hv1.2⟩

end Desingularization.WeakFactorization.Fans.Cobordism
