import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.ClosedPolydiscSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.EvaluationToField
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.IntegralEvaluation
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.IntegralLaurentSubalgebra
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.IntegralLaurentSubalgebraSupplement
open scoped BigOperators
section
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.coord_mem_laurentSubalgebra {p : ℕ} {π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K} {U : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K} (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U) {l : ℕ} (v : Fin l → K')
    (i : Fin c.n) : algebraMap K K' ((c.σ (c.C.coord i) : c.A) : K) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.laurentSubalgebra c.A (c.σ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.boundaryMonomial c)) v :=
  Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨_, rfl⟩)))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.inv_coord_mem_laurentSubalgebra {p : ℕ} {π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K} {U : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K} (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U) {l : ℕ} (v : Fin l → K')
    (hπ : ((c.σ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.boundaryMonomial c) : c.A) : K) ≠ 0) (i : Fin c.n) (hi : i ∈ c.C.xs) :
    (algebraMap K K' ((c.σ (c.C.coord i) : c.A) : K))⁻¹ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.laurentSubalgebra c.A (c.σ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.boundaryMonomial c)) v := by
  set X : Fin c.n → K' := fun j => algebraMap K K' ((c.σ (c.C.coord j) : c.A) : K) with hXd
  have hPi : algebraMap K K' ((c.σ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.boundaryMonomial c) : c.A) : K) = ∏ j, X j ^ c.C.α j := by
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.boundaryMonomial, map_prod, map_pow, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow, hXd]
  have hπ' : algebraMap K K' ((c.σ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.boundaryMonomial c) : c.A) : K) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap K K').injective).mpr hπ
  rw [hPi] at hπ'
  have hall := Finset.prod_ne_zero_iff.mp hπ'
  have hXi : X i ≠ 0 := fun h => hall i (Finset.mem_univ i) (by
    rw [h]; exact zero_pow (by have := c.C.α_pos i hi; omega))
  have hR : ∏ j ∈ Finset.univ.erase i, X j ^ c.C.α j ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => hall j (Finset.mem_univ j)
  obtain ⟨a, ha⟩ : ∃ a, c.C.α i = a + 1 := ⟨c.C.α i - 1, by have := c.C.α_pos i hi; omega⟩
  have key : (X i)⁻¹ =
      (∏ j, X j ^ c.C.α j)⁻¹ * (X i ^ a * ∏ j ∈ Finset.univ.erase i, X j ^ c.C.α j) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ha]
    field_simp
    ring
  change (X i)⁻¹ ∈ _
  rw [key, ← hPi]
  refine mul_mem (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr rfl))))
    (mul_mem (pow_mem (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.coord_mem_laurentSubalgebra c v i) a) (prod_mem fun j _ => pow_mem (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.coord_mem_laurentSubalgebra c v j) _))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.mem_laurentSubalgebra_of_isLaurentMonomial {p : ℕ} {π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K} {U : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K} (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U) {l : ℕ} (v : Fin l → K')
    (hπ : ((c.σ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.boundaryMonomial c) : c.A) : K) ≠ 0) (χ : K') (hχ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsLaurentMonomial c v χ) :
    χ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.laurentSubalgebra c.A (c.σ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.boundaryMonomial c)) v := by
  obtain ⟨a, b, ha, rfl⟩ := hχ
  refine mul_mem (prod_mem fun i _ => ?_) (prod_mem fun j _ => ?_)
  · by_cases hi : i ∈ c.C.xs
    · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.zpow_mem_of_mem_of_inv_mem (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.coord_mem_laurentSubalgebra c v i) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.inv_coord_mem_laurentSubalgebra c v hπ i hi) _
    · rw [ha i hi, zpow_zero]; exact one_mem _
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.zpow_mem_of_mem_of_inv_mem (x := v j) (R := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.laurentSubalgebra c.A (c.σ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.boundaryMonomial c)) v)
      (Algebra.subset_adjoin (Or.inl (Or.inr ⟨j, rfl⟩)))
      (Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)) _

end
end

end Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.IntegralLaurentSubalgebraSupplement
