import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.MonomialFactorization
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.TiltMaximumBound
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltValueLeLifts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.UnitMulMonomialOfNormBound
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.MonomialExponents
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.UnitMonomials
section
open IsLocalRing Classical
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable {n : ℕ} {S S' : Type u} [CommRing S] [CommRing S']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.logChartHom_monomial (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S') (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C C') (γ : Fin n → ℕ)
    (hγ : ∀ i, i ∉ C.xs → γ i = 0) :
    L.Φ (∏ i, C.coord i ^ γ i) = (∏ l, C'.coord l ^ (∑ i, γ i * L.a i l)) * ∏ i, L.u i ^ γ i := by
  rw [map_prod]
  have h1 : ∀ i, L.Φ (C.coord i ^ γ i) = ((∏ l, C'.coord l ^ L.a i l) * L.u i) ^ γ i := by
    intro i
    by_cases hi : i ∈ C.xs
    · rw [map_pow, L.hx i hi]
    · rw [hγ i hi, pow_zero, pow_zero, map_one]
  simp_rw [h1, mul_pow, Finset.prod_mul_distrib]
  congr 1
  simp_rw [← Finset.prod_pow, ← pow_mul]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.isUnit_prod_unitFactor_pow (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S') (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C C') (γ : Fin n → ℕ) :
    IsUnit (∏ i, L.u i ^ γ i) :=
  Finset.prod_induction _ IsUnit (fun _ _ ha hb => ha.mul hb) isUnit_one fun i _ => (L.u_unit i).pow _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.prod_pow_pow {M : Type*} [CommMonoid M] (t : Fin n → M) (g : Fin n → ℕ) (k : ℕ) :
    (∏ l, t l ^ g l) ^ k = ∏ l, t l ^ (k * g l) := by
  rw [← Finset.prod_pow]
  exact Finset.prod_congr rfl fun l _ => by rw [← pow_mul, mul_comm]

end

section
variable {kb Kb : Type u} [CommRing kb] [Field Kb] [Algebra kb Kb]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.isUnitIn_mono {A' R : Subalgebra kb Kb} (h : A' ≤ R) {f : Kb} (hf : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn A' f) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R f :=
  ⟨h hf.1, hf.2.1, h hf.2.2⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.v_eq_one_of_isUnitIn {w : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm kb Kb} {R : Subalgebra kb Kb} (hc : w.IsCentredAt R) {f : Kb} (hf : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R f) : w.v f = 1 :=
  le_antisymm (hc.2 f hf.1).1 (not_lt.1 fun h => ((hc.2 f hf.1).2.1 h) hf)

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.UnitMonomials
