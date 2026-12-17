import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.LocalQuotientDescent
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.SeminormOfPrime
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.AlgebraicPreliminaries.RegularLocalRing
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.UnitQuotients
section
section
open IsLocalRing
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.isUnitIn_div_iff {k K : Type u} [CommRing k] [Field K] [Algebra k K] {X : Subalgebra k K} {a b : K} (ha : a ∈ X)
    (hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn X b) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn X (a / b) ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn X a := by
  obtain ⟨hbX, hb0, hbi⟩ := hb
  constructor
  · rintro ⟨-, h0, hi⟩
    have ha0 : a ≠ 0 := fun h => h0 (by rw [h, zero_div])
    refine ⟨ha, ha0, ?_⟩
    have key : a⁻¹ = (a / b)⁻¹ * b⁻¹ := by field_simp
    rw [key]
    exact X.mul_mem hi hbi
  · rintro ⟨-, ha0, hai⟩
    refine ⟨by rw [div_eq_mul_inv]; exact X.mul_mem ha hbi, div_ne_zero ha0 hb0, ?_⟩
    rw [inv_div, div_eq_mul_inv]
    exact X.mul_mem hbX hai

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.UnitQuotients
