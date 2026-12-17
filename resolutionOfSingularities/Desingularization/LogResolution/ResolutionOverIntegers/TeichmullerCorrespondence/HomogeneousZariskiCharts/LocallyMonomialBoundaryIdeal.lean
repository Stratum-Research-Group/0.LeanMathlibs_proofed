import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.UnitsAndPowerSpans
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LocallyMonomialBoundaryIdeal
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SurjectiveOverWithBoundaryPullback Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LaurentAdjoin
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem isUnitIn_prod {R : Subalgebra Λ K} {ι' : Type*} (s : Finset ι') (f : ι' → K) (h : ∀ j ∈ s, IsUnitIn R (f j)) :
    IsUnitIn R (∏ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp [R.one_mem], by simp, by simp [R.one_mem]⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isUnitIn_mul (h a (Finset.mem_insert_self a s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem exists_ne_zero_mem_pullback_boundaryIdeal {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) {R : Subalgebra Λ K} (hR : R ∈ F.X) :
    ∃ f ∈ pullback F.X F.π R, f ≠ 0 := by
  obtain ⟨⟨s, -, -, hs, hX⟩, -⟩ := F.var
  have hR' := hR
  rw [hX] at hR'
  simp only [Set.mem_iUnion] at hR'
  obtain ⟨A, hA, hRA⟩ := hR'
  have hsub : spec A ⊆ F.X := by rw [hX]; exact Set.subset_biUnion_of_mem hA
  obtain ⟨S, -, -, ⟨f, hfS, hf0⟩, hπ⟩ := F.idl A (hs A hA) hsub
  refine ⟨f, Submodule.subset_span ⟨R, hR, ⟨le_refl _, subset_refl _⟩, ?_⟩, hf0⟩
  rw [hπ R hRA]; exact Submodule.subset_span hfS

theorem isIntegrallyClosed_of_mem_spec [FaithfulSMul Λ K] {A R : Subalgebra Λ K} (hA : IsNormalAffineChart A) (hR : R ∈ spec A) :
    ∀ x : K, IsIntegral R x → x ∈ R := by
  obtain ⟨q, hq, rfl⟩ := hR
  exact fun x hx => mem_localizationAt_of_isIntegral hq hA.2.2 x hx
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LocallyMonomialBoundaryIdeal
