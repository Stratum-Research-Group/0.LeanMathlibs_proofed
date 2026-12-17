import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.LogCoordinateMatching
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.ChartLocalizationAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.AdjoinInverseOfSpecSubset
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TorsorRationalFunctionField
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SpecOfAwayChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem le_of_mem_spec {B R : Subalgebra k K} (h : R ∈ spec B) : B ≤ R := by
  obtain ⟨P, -, rfl⟩ := h
  exact ExistsZariskiChartOnPolynomialExtension.le_localizationAt B P

theorem dominates_refl (R : Subalgebra k K) : Dominates R R := ⟨le_rfl, fun _ h => h⟩

theorem le_adjoinInverse (A : Subalgebra k K) (h : K) : A ≤ adjoinInverse A h :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem inv_mem_adjoinInverse (A : Subalgebra k K) (h : K) : h⁻¹ ∈ adjoinInverse A h :=
  Algebra.subset_adjoin (Or.inr rfl)

theorem pullback_of_eq_spanIn_singleton {W : PointSpace k K} {J : IdealSheaf k K} {g : K} (hJ : ∀ R, J R = spanIn R {g}) {R : Subalgebra k K}
    (hR : R ∈ W) : pullback W J R = spanIn R {g} := by
  unfold pullback
  unfold spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro f ⟨R'', -, hd, hf⟩
    have hf' : f ∈ Submodule.span R'' {g} := by rw [hJ R''] at hf; exact hf
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hf'
    refine Submodule.mem_span_singleton.2 ⟨⟨c, hd.1 c.2⟩, ?_⟩
    rw [Subalgebra.smul_def, Subalgebra.smul_def]
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    refine Submodule.subset_span ⟨R, hR, dominates_refl R, ?_⟩
    rw [hJ R]
    exact Submodule.subset_span rfl
end

section
variable {Λ K₁ K₂ : Type u} [CommRing Λ] [Field K₁] [Field K₂] [Algebra Λ K₁] [Algebra K₁ K₂] [Algebra Λ K₂]
  [IsScalarTower Λ K₁ K₂]

theorem productChartRing_eq_laurentChart {r : ℕ} (B₁ : Subalgebra Λ K₁) (I : Finset (Fin r)) (x' : Fin r → K₁) (X : Fin r → K₂)
    (hx : ∀ i ∉ I, x' i = 1) : productChartRing B₁ I (torusFiberCoords x' X) X = laurentChart B₁ (torusFiberCoords x' X) := by
  unfold productChartRing laurentChart
  congr 1
  have hz : ∀ i ∉ I, torusFiberCoords x' X i = X i := fun i hi => by simp [torusFiberCoords, hx i hi]
  ext y
  simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_range]
  constructor
  · rintro ((h | ⟨i, hi, h | h⟩) | ⟨i, hi, h | h⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨i, h.symm⟩)
    · exact Or.inr ⟨i, h⟩
    · exact Or.inl (Or.inr ⟨i, by rw [hz i hi, h]⟩)
    · exact Or.inr ⟨i, by rw [hz i hi]; exact h⟩
  · rintro ((h | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact Or.inl (Or.inl h)
    · by_cases hi : i ∈ I
      · exact Or.inl (Or.inr ⟨i, hi, Or.inl rfl⟩)
      · exact Or.inr ⟨i, hi, Or.inl (hz i hi)⟩
    · by_cases hi : i ∈ I
      · exact Or.inl (Or.inr ⟨i, hi, Or.inr rfl⟩)
      · exact Or.inr ⟨i, hi, Or.inr (by rw [hz i hi])⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts
