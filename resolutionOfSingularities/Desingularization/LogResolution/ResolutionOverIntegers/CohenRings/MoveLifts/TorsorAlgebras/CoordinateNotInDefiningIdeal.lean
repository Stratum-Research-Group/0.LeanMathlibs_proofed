import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltChartCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.UnitsInAndPrimeFactorization
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.AdjoinInverseChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.DefiningEquationCoordinates

universe w

theorem coord_ne_mul_add_definingEquation_mul {n : ℕ} {S : Type w} [CommRing S] {p : ℕ} (hp : p.Prime) (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S)
    {k : Type w} [Field k] (φ0 : S →+* k) (hF : φ0 (C.definingEquation p) = 0) {a b : Fin n} (hab : a ≠ b) (htb : φ0 (C.coord b) = 0)
    (hαb : 1 ≤ C.α b) (s y : S) : C.coord a ≠ s * C.coord b + C.definingEquation p * y := by
  classical
  intro heq
  let δ := C.partialDerivation hp a
  have hδt : ∀ l, δ (C.coord l) = if l = a then 1 else 0 := fun l => C.partialDerivation_coord hp a l
  have hα : C.α b ≠ 0 := by omega
  have hx : φ0 C.monomial = 0 := by
    rw [StrictLogChart.monomial, map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ b) (by rw [map_pow, htb]; exact zero_pow hα)
  have hδx : φ0 (δ C.monomial) = 0 := by
    rw [StrictLogChart.monomial, ← Finset.mul_prod_erase _ _ (Finset.mem_univ b), Derivation.leibniz, Derivation.leibniz_pow, hδt,
      if_neg (Ne.symm hab)]
    simp [htb, hα]
  have hδF : φ0 (δ (C.definingEquation p)) = 0 := by
    rw [StrictLogChart.definingEquation, map_sub, Derivation.map_natCast, Derivation.leibniz]
    simp [hx, hδx]
  have h := congrArg (fun z => φ0 (δ z)) heq
  simp only [map_add, Derivation.leibniz, hδt, if_neg (Ne.symm hab), smul_eq_mul, map_mul, htb, hF, hδF, if_true,
    map_one, mul_zero, zero_mul, map_zero, add_zero] at h
  exact one_ne_zero h

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.DefiningEquationCoordinates
