import Desingularization.SemistableReduction.SeriesFamilies.ResidueFieldGenerators
import Desingularization.MaximalIdealGenerators.CotangentSpanGenerators
namespace Desingularization.SemistableReduction.BallFamilies.ExistsHomogeneousLogCoord
open Desingularization.LogRegularModels IsLocalRing
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem image_coe_preimage_eq_of_subset (R : Subalgebra k K) (S : Set K) (hS : S ⊆ R) :
    ((↑) : R → K) '' {x : R | (x : K) ∈ S} = S := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact hz
  · intro hx
    exact ⟨⟨x, hS hx⟩, hx, rfl⟩

theorem exists_nonUnits_eq_spanIn_union_of_mem_or_zero (R : Subalgebra k K) [IsLocalRing R] [IsNoetherianRing R] (Mk Hk : Set K) {c : ℕ}
    (y : Fin c → K) (hM : Mk ⊆ Desingularization.LogRegularModels.nonUnits R) (hH : Hk ⊆ Desingularization.LogRegularModels.nonUnits R) (hy : ∀ i, y i ∈ Desingularization.LogRegularModels.nonUnits R)
    (h1 : Desingularization.LogRegularModels.nonUnits R = Desingularization.LogRegularModels.spanIn R (Mk ∪ Set.range y)) (h2 : Desingularization.LogRegularModels.nonUnits R = Desingularization.LogRegularModels.spanIn R Hk) :
    ∃ y' : Fin c → K, (∀ i, y' i ∈ Hk ∨ y' i = 0) ∧ Desingularization.LogRegularModels.nonUnits R = Desingularization.LogRegularModels.spanIn R (Mk ∪ Set.range y') := by
  have hsub : Desingularization.LogRegularModels.nonUnits R ⊆ (R : Set K) := fun x hx => hx.1
  set MR : Set R := {x | (x : K) ∈ Mk}
  set HR : Set R := {x | (x : K) ∈ Hk}
  set yR : Fin c → R := fun i => ⟨y i, (hy i).1⟩
  have hMR : MR ⊆ maximalIdeal R := fun x hx => (mem_nonUnits_coe_iff_mem_maximalIdeal R x).1 (hM hx)
  have hHR : HR ⊆ maximalIdeal R := fun x hx => (mem_nonUnits_coe_iff_mem_maximalIdeal R x).1 (hH hx)
  have hyR : ∀ i, yR i ∈ maximalIdeal R := fun i => (mem_nonUnits_coe_iff_mem_maximalIdeal R (yR i)).1 (hy i)
  have himM : ((↑) : R → K) '' MR = Mk := image_coe_preimage_eq_of_subset R Mk (hM.trans hsub)
  have himH : ((↑) : R → K) '' HR = Hk := image_coe_preimage_eq_of_subset R Hk (hH.trans hsub)
  have inj : Function.Injective (Set.image ((↑) : R → K)) :=
    Set.image_injective.2 Subtype.coe_injective
  have e1 : Ideal.span (MR ∪ Set.range yR) = maximalIdeal R := by
    apply SetLike.coe_injective
    apply inj
    rw [← spanIn_image_eq_image_span, Set.image_union, himM, ← Set.range_comp, ← nonUnits_eq_image_maximalIdeal]
    exact h1.symm
  have e2 : Ideal.span HR = maximalIdeal R := by
    apply SetLike.coe_injective
    apply inj
    rw [← spanIn_image_eq_image_span, himH, ← nonUnits_eq_image_maximalIdeal]
    exact h2.symm
  obtain ⟨y'R, hy'H, hy'span⟩ := Desingularization.Families.CotangentGenerators.exists_mem_or_eq_zero_span_union_eq_maximalIdeal MR HR yR hMR hHR hyR e1 e2
  refine ⟨fun i => (y'R i : K), fun i => ?_, ?_⟩
  · rcases hy'H i with h | h
    · exact Or.inl h
    · right
      show ((y'R i : R) : K) = 0
      rw [h]
      rfl
  · rw [nonUnits_eq_image_maximalIdeal, ← hy'span, ← spanIn_image_eq_image_span, Set.image_union, himM, ← Set.range_comp]
    rfl

end Desingularization.SemistableReduction.BallFamilies.ExistsHomogeneousLogCoord
