import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousSpanLocalization
import Desingularization.MaximalIdealGenerators.CotangentSpanGenerators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension IsLocalRing
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem coe_mem_nonUnitsIn_iff (R : Subalgebra k K) [IsLocalRing R] (x : R) :
    (x : K) ∈ nonUnitsIn R ↔ x ∈ maximalIdeal R := by
  simp only [nonUnitsIn, Set.mem_setOf_eq, NormalAffineChart.isUnitIn_iff_isUnit, SetLike.coe_mem, true_and, mem_maximalIdeal,
    mem_nonunits_iff]

theorem nonUnitsIn_eq_image_maximalIdeal (R : Subalgebra k K) [IsLocalRing R] :
    nonUnitsIn R = ((↑) : R → K) '' (maximalIdeal R : Set R) := by
  ext f
  constructor
  · rintro ⟨hf, h⟩
    exact ⟨⟨f, hf⟩, (coe_mem_nonUnitsIn_iff R ⟨f, hf⟩).1 ⟨hf, h⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact (coe_mem_nonUnitsIn_iff R x).2 hx

theorem spanIn_image_coe (R : Subalgebra k K) (T : Set R) :
    spanIn R (((↑) : R → K) '' T) = ((↑) : R → K) '' (Ideal.span T : Set R) := by
  unfold spanIn
  have h : (((↑) : R → K)) = (Algebra.linearMap R K : R → K) := rfl
  rw [h, Submodule.span_image, Submodule.map_coe]

theorem image_coe_preimage_eq_of_subset (R : Subalgebra k K) (S : Set K) (hS : S ⊆ R) :
    ((↑) : R → K) '' {x : R | (x : K) ∈ S} = S := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact hz
  · intro hx
    exact ⟨⟨x, hS hx⟩, hx, rfl⟩

theorem exists_mem_or_eq_zero_nonUnitsIn_eq_spanIn_union (R : Subalgebra k K) [IsLocalRing R] [IsNoetherianRing R] (Mk Hk : Set K) {c : ℕ}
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
  have himM : ((↑) : R → K) '' MR = Mk := image_coe_preimage_eq_of_subset R Mk (hM.trans hsub)
  have himH : ((↑) : R → K) '' HR = Hk := image_coe_preimage_eq_of_subset R Hk (hH.trans hsub)
  have inj : Function.Injective (Set.image ((↑) : R → K)) :=
    Set.image_injective.2 Subtype.coe_injective
  have e1 : Ideal.span (MR ∪ Set.range yR) = maximalIdeal R := by
    apply SetLike.coe_injective
    apply inj
    rw [← spanIn_image_coe, Set.image_union, himM, ← Set.range_comp, ← nonUnitsIn_eq_image_maximalIdeal]
    exact h1.symm
  have e2 : Ideal.span HR = maximalIdeal R := by
    apply SetLike.coe_injective
    apply inj
    rw [← spanIn_image_coe, himH, ← nonUnitsIn_eq_image_maximalIdeal]
    exact h2.symm
  obtain ⟨y'R, hy'H, hy'span⟩ := Desingularization.Families.CotangentGenerators.exists_mem_or_eq_zero_span_union_eq_maximalIdeal MR HR yR hMR hHR hyR e1 e2
  refine ⟨fun i => (y'R i : K), fun i => ?_, ?_⟩
  · rcases hy'H i with h | h
    · exact Or.inl h
    · right
      show ((y'R i : R) : K) = 0
      rw [h]
      rfl
  · rw [nonUnitsIn_eq_image_maximalIdeal, ← hy'span, ← spanIn_image_coe, Set.image_union, himM, ← Set.range_comp]
    rfl

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates
