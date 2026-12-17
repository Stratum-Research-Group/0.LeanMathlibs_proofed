import Desingularization.WeakFactorization.Fans.Cobordism.CoordinateSums
import Desingularization.WeakFactorization.Fans.Cobordism.Hypotheses
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans.Cobordism
open Desingularization.WeakFactorization Desingularization.WeakFactorization.Fans

variable {m : ℕ}

theorem subset_rays_of_mem_cones {Δ : RegularFan m} {σ : Finset (Fin m → ℤ)} (h : σ ∈ Δ.cones) : σ ⊆ rays Δ := by
  intro v hv
  unfold rays
  exact Finset.mem_biUnion.2 ⟨σ, h, hv⟩

theorem mem_cobordismCones_iff {Δ₀ Δ' : RegularFan m} {ψ : (Fin m → ℚ) → ℚ} {σ : Finset (Fin (m + 1) → ℤ)} :
    σ ∈ cobordismCones Δ₀ Δ' ψ ↔ ∃ σ₀ P Q, AdmissibleFacePair Δ₀ Δ' σ₀ P Q ∧ σ = P.image lowerVertex ∪ Q.image (upperVertex Δ₀ Δ' ψ) := by
  unfold cobordismCones
  constructor
  · intro h
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h
    exact ⟨x.1, x.2.1, x.2.2, (Finset.mem_filter.1 hx).2, rfl⟩
  · rintro ⟨σ₀, P, Q, hA, rfl⟩
    refine Finset.mem_image.2 ⟨(σ₀, P, Q), Finset.mem_filter.2 ⟨?_, hA⟩, rfl⟩
    exact Finset.mem_product.2 ⟨hA.1, Finset.mem_product.2
      ⟨Finset.mem_powerset.2 (hA.2.1.trans (subset_rays_of_mem_cones hA.1)), hA.2.2.1⟩⟩

private theorem rationalCone_subset_of_subset {s t : Finset (Fin m → ℤ)} (h : s ⊆ t) :
    rationalCone s ⊆ rationalCone t := by
  rintro x ⟨c, hc, rfl⟩
  refine ⟨fun v => if v ∈ s then c v else 0, fun v => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact hc v
    · exact le_refl 0
  · rw [← Finset.sum_subset h]
    · exact Finset.sum_congr rfl (fun v hv => by dsimp only; rw [if_pos hv])
    · intro v _ hv
      dsimp only
      rw [if_neg hv, zero_smul]

theorem admissibleFacePair_mono {Δ₀ Δ' : RegularFan m} {σ₀ P Q P' Q' : Finset (Fin m → ℤ)} (h : AdmissibleFacePair Δ₀ Δ' σ₀ P Q)
    (hP : P' ⊆ P) (hQ : Q' ⊆ Q) : AdmissibleFacePair Δ₀ Δ' σ₀ P' Q' := by
  obtain ⟨h0, hPs, hQc, hQs, hlex⟩ := h
  exact ⟨h0, hP.trans hPs, Δ'.face_mem Q hQc Q' hQ, (rationalCone_subset_of_subset hQ).trans hQs,
    fun p hp => (rationalCone_subset_of_subset hQ).trans (hlex p (hP hp))⟩

theorem cobordismConesClosedUnderFaces : CobordismConesClosedUnderFaces := by
  unfold CobordismConesClosedUnderFaces
  intro m Δ₀ Δ' ψ _ σ hσ τ hτ
  obtain ⟨σ₀, P, Q, hA, rfl⟩ := mem_cobordismCones_iff.1 hσ
  refine mem_cobordismCones_iff.2 ⟨σ₀, P.filter (fun p => lowerVertex p ∈ τ),
    Q.filter (fun q => upperVertex Δ₀ Δ' ψ q ∈ τ),
    admissibleFacePair_mono hA (Finset.filter_subset _ _) (Finset.filter_subset _ _), ?_⟩
  ext x
  constructor
  · intro hx
    rcases Finset.mem_union.1 (hτ hx) with h | h
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 h
      exact Finset.mem_union.2 (Or.inl (Finset.mem_image.2 ⟨p, Finset.mem_filter.2 ⟨hp, hx⟩, rfl⟩))
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 h
      exact Finset.mem_union.2 (Or.inr (Finset.mem_image.2 ⟨q, Finset.mem_filter.2 ⟨hq, hx⟩, rfl⟩))
  · intro hx
    rcases Finset.mem_union.1 hx with h | h
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 h
      exact (Finset.mem_filter.1 hp).2
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 h
      exact (Finset.mem_filter.1 hq).2

end Desingularization.WeakFactorization.Fans.Cobordism
