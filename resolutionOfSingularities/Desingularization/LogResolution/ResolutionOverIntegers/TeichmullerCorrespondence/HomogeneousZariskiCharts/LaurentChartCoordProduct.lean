import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.LaurentChartAway
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.AdjoinCoordsNormality
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LaurentChartPoints
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTorsorWithMonomialBoundaryNoetherian Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorusTorsorIsAffine Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JouanolouTrick
universe u

section
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Field K'] [Algebra Λ K] [Algebra K K'] [Algebra Λ K']
  [IsScalarTower Λ K K'] {r : ℕ}

def coordProd (z : Fin r → K') : K' := ∏ i, z i

theorem coord_ne_zero (z : Fin r → K') (hz : AlgebraicIndependent K z) (i : Fin r) : z i ≠ 0 := hz.ne_zero i

theorem coordProd_ne_zero (z : Fin r → K') (hz : AlgebraicIndependent K z) : coordProd z ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => coord_ne_zero z hz i

theorem coordProd_mem_adjoinCoords (A : Subalgebra Λ K) (z : Fin r → K') : coordProd z ∈ adjoinCoords A z :=
  prod_mem fun i _ => Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)

theorem coordProd_mem_laurentChart (A : Subalgebra Λ K) (z : Fin r → K') : coordProd z ∈ laurentChart A z :=
  prod_mem fun i _ => mem_laurentChart A z i

theorem coordProd_inv_mem_laurentChart (A : Subalgebra Λ K) (z : Fin r → K') : (coordProd z)⁻¹ ∈ laurentChart A z := by
  unfold coordProd
  rw [← Finset.prod_inv_distrib]
  exact prod_mem fun i _ => inv_mem_laurentChart A z i

theorem adjoinCoords_le_laurentChart (A : Subalgebra Λ K) (z : Fin r → K') : adjoinCoords A z ≤ laurentChart A z := by
  unfold adjoinCoords
  rw [Algebra.adjoin_le_iff]
  rintro y (hy | ⟨i, rfl⟩)
  · exact mapToExtensionField_le_laurentChart A z hy
  · exact mem_laurentChart A z i

theorem coord_inv_eq (z : Fin r → K') (hz : AlgebraicIndependent K z) (i : Fin r) :
    (z i)⁻¹ = (∏ j ∈ Finset.univ.erase i, z j) * (coordProd z)⁻¹ := by
  have h := Finset.prod_erase_mul Finset.univ z (Finset.mem_univ i)
  have hne : (∏ j ∈ Finset.univ.erase i, z j) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => coord_ne_zero z hz j
  unfold coordProd
  rw [← h, mul_inv, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

theorem laurentChart_eq_away (A : Subalgebra Λ K) (z : Fin r → K') (hz : AlgebraicIndependent K z) :
    laurentChart A z = away (adjoinCoords A z) (coordProd z) := by
  apply le_antisymm
  · refine laurentChart_le (fun b hb => le_away _ _ (Algebra.subset_adjoin (Or.inl (mem_mapToExtensionField.2 ⟨b, hb, rfl⟩))))
      (fun i => le_away _ _ (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))) (fun i => ?_)
    rw [coord_inv_eq z hz i]
    exact mul_mem (le_away _ _ (prod_mem fun j _ => Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)))
      (inv_mem_away _ _)
  · exact away_le (adjoinCoords_le_laurentChart A z) (coordProd_inv_mem_laurentChart A z)

theorem isNormalAffineChart_laurentChart [FaithfulSMul Λ K] [FaithfulSMul Λ K'] (hb : ChartAxioms Λ) {B : Subalgebra Λ K} (hB : IsNormalAffineChart B)
    (z : Fin r → K') (hz : AlgebraicIndependent K z) (hzt : IntermediateField.adjoin K (Set.range z) = ⊤) :
    IsNormalAffineChart (laurentChart B z) := by
  rw [laurentChart_eq_away B z hz]
  exact (hb.away_chart (isNormalAffineChart_adjoinCoords hb hB z hz hzt) (coordProd_mem_adjoinCoords B z) (coordProd_ne_zero z hz)).1

theorem isUnitIn_coordProd {R' : Subalgebra Λ K'} {A : Subalgebra Λ K} (z : Fin r → K') (hz : AlgebraicIndependent K z)
    (h : laurentChart A z ≤ R') : IsUnitIn R' (coordProd z) :=
  ⟨h (coordProd_mem_laurentChart A z), coordProd_ne_zero z hz, h (coordProd_inv_mem_laurentChart A z)⟩

theorem mem_spec_adjoinCoords_of_mem_spec_laurentChart [FaithfulSMul Λ K'] (hb : ChartAxioms Λ) {R₀ : Subalgebra Λ K} {R' : Subalgebra Λ K'}
    (z : Fin r → K') (hz : AlgebraicIndependent K z) (hR : R' ∈ spec (laurentChart R₀ z)) :
    R' ∈ spec (adjoinCoords R₀ z) := by
  have hle := le_of_mem_spec hR
  exact mem_spec_of_le_away hb hR ((adjoinCoords_le_laurentChart R₀ z).trans hle) (coordProd_mem_adjoinCoords R₀ z) (isUnitIn_coordProd z hz hle)
    (laurentChart_eq_away R₀ z hz).le

end
end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LaurentChartPoints
