import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallTransportPropertiesSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.JacobianBallPoint
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogPartialDerivative
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogPartialDerivativeSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.LogPartialDerivative
section

open MvPowerSeries

universe u w w'

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.isDomain_of_perfectCompleteValuation (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) : IsDomain O := by
  have : Nontrivial O := CharP.nontrivial_of_char_ne_one (R := O) (Fact.out : Nat.Prime p).ne_one
  have : NoZeroDivisors O := ⟨fun {a b} hab => by
    have h := congrArg V.v hab
    rw [map_mul, map_zero, mul_eq_zero] at h
    rcases h with h | h
    · exact Or.inl (V.eq_zero _ h)
    · exact Or.inr (V.eq_zero _ h)⟩
  exact NoZeroDivisors.to_isDomain O

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.teichmuller_ne_zero {a : O} (ha : a ≠ 0) : (WittVector.teichmuller p a) ≠ 0 := by
  intro h
  apply ha
  have := congrArg (fun x : WittVector p O => x.coeff 0) h
  simpa [WittVector.teichmuller_coeff_zero] using this

variable {n : ℕ} {S : Type w} {S' : Type w'} [CommRing S] [CommRing S']

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.logJacobianTransition (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S') (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C C') :
    Matrix (Fin n) (Fin n) S' :=
  Matrix.of fun i l => if i ∈ C.xs then
      (L.a i l : S') + C'.logCoordOrOne l * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.partialDeriv C' l (L.u i) * ↑((L.u_unit i).unit⁻¹)
    else C'.logCoordOrOne l * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.partialDeriv C' l (L.Φ (C.coord i))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.nu_mul_partialDeriv_map_coord (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S') (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C C') (i : Fin n) (hi : i ∈ C.xs)
    (l : Fin n) : C'.logCoordOrOne l * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.partialDeriv C' l (L.Φ (C.coord i)) = L.Φ (C.coord i) * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.logJacobianTransition C C' L i l := by
  have hu : L.u i * ↑((L.u_unit i).unit⁻¹) = 1 := (L.u_unit i).mul_val_inv
  have hP := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.logCoordOrOne_mul_partialDeriv_prod_pow C' l (L.a i) (fun m hm => L.a_zero i m hm)
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.logJacobianTransition, Matrix.of_apply, if_pos hi]
  rw [L.hx i hi, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.partialDeriv_mul]
  linear_combination (L.u i) * hP -
    (∏ m, C'.coord m ^ L.a i m) * C'.logCoordOrOne l * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.partialDeriv C' l (L.u i) * hu

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.lift_map_coord_ne_zero (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S') (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C C')
    (j' : S' →+* WittVector p O) (τ' : Fin n → O) (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C' j' τ') (i : Fin n)
    (hi : i ∈ C.xs) :
    j' (L.Φ (C.coord i)) ≠ 0 := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.isDomain_of_perfectCompleteValuation V
  rw [L.hx i hi, map_mul, map_prod]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ => ?_) ((L.u_unit i).map j').ne_zero
  by_cases hm : m ∈ C'.xs
  · rw [map_pow]
    apply pow_ne_zero
    obtain ⟨w, hw, he⟩ := hL.1 m hm
    rw [he]
    refine mul_ne_zero (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.teichmuller_ne_zero ?_) hw.ne_zero
    intro h0
    apply hL.2.1
    apply Finset.prod_eq_zero (Finset.mem_univ m)
    rw [h0, zero_pow]
    exact Nat.one_le_iff_ne_zero.mp (C'.α_pos m hm)
  · rw [L.a_zero i m hm, pow_zero, map_one]
    exact one_ne_zero

end

section

open MvPowerSeries

universe u w w'

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.jacDetIsIntrinsic (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (n : ℕ) (S : Type w) (S' : Type w') [CommRing S]
    [CommRing S'] : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.JacDetIsIntrinsic V n S S' := by
  intro C C' L
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.isDomain_of_perfectCompleteValuation V
  refine ⟨(_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.logJacobianTransition C C' L).det, ?_⟩
  intro j' τ' J' E hL hJ _hE0 hE
  have hc : ∀ i l, coeff (Finsupp.single l 1) (E i) = j' (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.logJacobianTransition C C' L i l) := by
    intro i l
    have h := congrArg (coeff (Finsupp.single l 1)) (hE i)
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.coeff_single_one_eq_logCoordOrOne_mul_partialDeriv C' j' J' hJ.1 hJ.2 l] at h
    rw [← MvPowerSeries.c_eq_algebraMap, map_add, coeff_C, coeff_C_mul] at h
    simp only [Finsupp.single_eq_zero, one_ne_zero, if_false, zero_add] at h
    by_cases hi : i ∈ C.xs
    · have hν : C.logCoordOrOne i = C.coord i := by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne, hi]
      rw [hν, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.nu_mul_partialDeriv_map_coord C C' L i hi l, map_mul] at h
      exact (mul_left_cancel₀ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.lift_map_coord_ne_zero V C C' L j' τ' hL i hi) h).symm
    · have hν : C.logCoordOrOne i = 1 := by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne, hi]
      rw [hν, map_one, map_one, one_mul] at h
      rw [← h]
      simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.logJacobianTransition, hi]
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.jacobianDet
  rw [RingHom.map_det]
  congr 1
  ext i l
  simp [hc]

end

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.LogPartialDerivative
