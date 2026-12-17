import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ConormalQuotients.SymmetricAlgebraRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.RegularQuotients.SymmetricAlgebraIdealGenerators
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ConormalProjectivity
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras
universe u
namespace SymmetricAlgebraGeneration

theorem map_sup_span_le_span_sup_sq {R S F : Type*} [CommRing R] [CommRing S] [FunLike F R S] [RingHomClass F R S] (φ : F) {m k : ℕ}
    (II : Ideal R) (FF : Fin k → R) (n : Fin m → R) (E : Matrix (Fin m) (Fin m) R) (z : Fin m → S)
    (hII : II ≤ Ideal.span (Set.range n) ⊔ II ^ 2 ⊔ Ideal.span (Set.range FF))
    (hE : ∀ i j, (E * E - E) i j ∈ II ^ 2) (hn : ∀ j, ∑ i, E i j * n i - n j ∈ II ^ 2 ⊔ Ideal.span (Set.range FF)) :
    Ideal.map φ II ⊔ Ideal.span (Set.range fun i => z i - ∑ j, φ (E j i) * z j) ≤
      Ideal.span (Set.range (fun j => ∑ i, φ (E i j) * (φ (n i) - z i) + z j) ∪ Set.range fun j => φ (FF j)) ⊔
        (Ideal.map φ II ⊔ Ideal.span (Set.range fun i => z i - ∑ j, φ (E j i) * z j)) ^ 2 := by
  set I := Ideal.map φ II ⊔ Ideal.span (Set.range fun i => z i - ∑ j, φ (E j i) * z j) with hIdef
  set K := Ideal.span (Set.range (fun j => ∑ i, φ (E i j) * (φ (n i) - z i) + z j) ∪ Set.range fun j => φ (FF j)) ⊔
    I ^ 2 with hKdef
  have hf : ∀ j, (∑ i, φ (E i j) * (φ (n i) - z i) + z j) ∈ K := fun j =>
    Ideal.mem_sup_left (Ideal.subset_span (Or.inl ⟨j, rfl⟩))
  have hFF : ∀ j, φ (FF j) ∈ K := fun j => Ideal.mem_sup_left (Ideal.subset_span (Or.inr ⟨j, rfl⟩))
  have hsq : ∀ x ∈ II ^ 2, φ x ∈ K := by
    intro x hx
    have h1 : φ x ∈ Ideal.map φ (II ^ 2) := Ideal.mem_map_of_mem φ hx
    rw [Ideal.map_pow] at h1
    exact Ideal.mem_sup_right (Ideal.pow_right_mono (le_sup_left : Ideal.map φ II ≤ I) 2 h1)
  have hg : ∀ j, z j - ∑ i, φ (E i j) * z i ∈ K := by
    intro j
    rw [SymmetricAlgebraGenerators.sub_sum_mul_eq (fun i j => φ (E i j)) (fun i => φ (n i)) z j]
    refine K.add_mem (K.sub_mem (hf j) (K.sum_mem fun i _ => K.mul_mem_left _ (hf i)))
      (K.sum_mem fun k _ => K.mul_mem_right _ ?_)
    have : (∑ i, φ (E k i) * φ (E i j)) - φ (E k j) = φ ((E * E - E) k j) := by
      simp [Matrix.mul_apply, map_sum, map_mul, map_sub]
    rw [this]
    exact hsq _ (hE k j)
  have hsqF : ∀ x ∈ II ^ 2 ⊔ Ideal.span (Set.range FF), φ x ∈ K := by
    intro x hx
    have hle : II ^ 2 ⊔ Ideal.span (Set.range FF) ≤ K.comap φ := by
      refine sup_le (fun y hy => hsq y hy) ?_
      rw [Ideal.span_le, Set.range_subset_iff]
      exact hFF
    exact hle hx
  have hnK : ∀ j, φ (n j) ∈ K := by
    intro j
    have e1 : φ (n j) = (∑ i, φ (E i j) * (φ (n i) - z i) + z j) - (z j - ∑ i, φ (E i j) * z i) -
        φ (∑ i, E i j * n i - n j) := by
      simp only [map_sub, map_sum, map_mul, mul_sub, Finset.sum_sub_distrib]
      ring
    rw [e1]
    exact K.sub_mem (K.sub_mem (hf j) (hg j)) (hsqF _ (hn j))
  refine sup_le ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    refine hII.trans (sup_le (sup_le ?_ fun y hy => hsq y hy) ?_)
    · rw [Ideal.span_le, Set.range_subset_iff]
      exact hnK
    · rw [Ideal.span_le, Set.range_subset_iff]
      exact hFF
  · rw [Ideal.span_le, Set.range_subset_iff]
    exact hg

end SymmetricAlgebraGeneration

theorem symmetricAlgebraIdealGeneration : SymmetricAlgebraIdealGeneration.{u} := by
  intro Λ _ r N₀ m' k II FF n E hFF hn hII hE hEn
  refine ⟨fun j => ?_, fun j => Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (hFF j)), ?_⟩
  · exact SymmetricAlgebraGenerators.sum_mul_sub_add_mem_map_sup_span (symInclusion (m' := m')) II n E symVar hn j
  · exact SymmetricAlgebraGeneration.map_sup_span_le_span_sup_sq (symInclusion (m' := m')) II FF n E symVar hII hE hEn

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ConormalProjectivity
