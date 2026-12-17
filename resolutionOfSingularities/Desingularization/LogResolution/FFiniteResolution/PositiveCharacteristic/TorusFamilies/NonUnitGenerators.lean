import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.ResidueCoordinates
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CotangentSpaceGenerators

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ExistsHomogeneousLogCoord
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations IsLocalRing
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem image_coe_preimage_eq (R : Subalgebra k K) (S : Set K) (hS : S ⊆ R) :
    ((↑) : R → K) '' {x : R | (x : K) ∈ S} = S := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact hz
  · intro hx
    exact ⟨⟨x, hS hx⟩, hx, rfl⟩

theorem exists_nonUnitsIn_eq_spanIn_union_of_mem (R : Subalgebra k K) [IsLocalRing R] [IsNoetherianRing R] (Mk Hk : Set K) {c : ℕ}
    (y : Fin c → K) (hM : Mk ⊆ nonUnitsIn R) (hH : Hk ⊆ nonUnitsIn R) (hy : ∀ i, y i ∈ nonUnitsIn R)
    (h1 : nonUnitsIn R = spanIn R (Mk ∪ Set.range y)) (h2 : nonUnitsIn R = spanIn R Hk) :
    ∃ y' : Fin c → K, (∀ i, y' i ∈ Hk ∨ y' i = 0) ∧ nonUnitsIn R = spanIn R (Mk ∪ Set.range y') := by
  have hsub : nonUnitsIn R ⊆ (R : Set K) := fun x hx => hx.1
  set MR : Set R := {x | (x : K) ∈ Mk}
  set HR : Set R := {x | (x : K) ∈ Hk}
  set yR : Fin c → R := fun i => ⟨y i, (hy i).1⟩
  have hMR : MR ⊆ maximalIdeal R := fun x hx => (coe_mem_nonUnitsIn_iff R x).1 (hM hx)
  have hHR : HR ⊆ maximalIdeal R := fun x hx => (coe_mem_nonUnitsIn_iff R x).1 (hH hx)
  have hyR : ∀ i, yR i ∈ maximalIdeal R := fun i => (coe_mem_nonUnitsIn_iff R (yR i)).1 (hy i)
  have himM : ((↑) : R → K) '' MR = Mk := image_coe_preimage_eq R Mk (hM.trans hsub)
  have himH : ((↑) : R → K) '' HR = Hk := image_coe_preimage_eq R Hk (hH.trans hsub)
  have inj : Function.Injective (Set.image ((↑) : R → K)) :=
    Set.image_injective.2 Subtype.coe_injective
  have e1 : Ideal.span (MR ∪ Set.range yR) = maximalIdeal R := by
    apply SetLike.coe_injective
    apply inj
    rw [← spanIn_image_eq_image_span, Set.image_union, himM, ← Set.range_comp, ← nonUnitsIn_eq_image_maximalIdeal]
    exact h1.symm
  have e2 : Ideal.span HR = maximalIdeal R := by
    apply SetLike.coe_injective
    apply inj
    rw [← spanIn_image_eq_image_span, himH, ← nonUnitsIn_eq_image_maximalIdeal]
    exact h2.symm
  obtain ⟨y'R, hy'H, hy'span⟩ := exists_span_union_eq_maximalIdeal_of_mem_generators MR HR yR hMR hHR hyR e1 e2
  refine ⟨fun i => (y'R i : K), fun i => ?_, ?_⟩
  · rcases hy'H i with h | h
    · exact Or.inl h
    · right
      show ((y'R i : R) : K) = 0
      rw [h]
      rfl
  · rw [nonUnitsIn_eq_image_maximalIdeal, ← hy'span, ← spanIn_image_eq_image_span, Set.image_union, himM, ← Set.range_comp]
    rfl

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ExistsHomogeneousLogCoord
