import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.LogPartialDerivative
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogJacobianMatrix

open MvPowerSeries Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

universe u w w'

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem isDomain (V : PerfectCompleteValuation p O) : IsDomain O := by
  have : Nontrivial O := CharP.nontrivial_of_char_ne_one (R := O) (Fact.out : Nat.Prime p).ne_one
  have : NoZeroDivisors O := ⟨fun {a b} hab => by
    have h := congrArg V.v hab
    rw [map_mul, map_zero, mul_eq_zero] at h
    rcases h with h | h
    · exact Or.inl (V.eq_zero _ h)
    · exact Or.inr (V.eq_zero _ h)⟩
  exact NoZeroDivisors.to_isDomain O

theorem teichmuller_ne_zero {a : O} (ha : a ≠ 0) : (WittVector.teichmuller p a) ≠ 0 := by
  intro h
  apply ha
  have := congrArg (fun x : WittVector p O => x.coeff 0) h
  simpa [WittVector.teichmuller_coeff_zero] using this

variable {n : ℕ} {S : Type w} {S' : Type w'} [CommRing S] [CommRing S']

noncomputable def logJacobianMatrix (C : StrictLogChart p n S) (C' : StrictLogChart p n S') (L : LogLift p C C') :
    Matrix (Fin n) (Fin n) S' :=
  Matrix.of fun i l => if i ∈ C.xs then
      (L.a i l : S') + C'.logFactor l * partialDeriv C' l (L.u i) * ↑((L.u_unit i).unit⁻¹)
    else C'.logFactor l * partialDeriv C' l (L.Φ (C.coord i))

theorem logFactor_mul_partialDeriv_toRingHom_coord (C : StrictLogChart p n S) (C' : StrictLogChart p n S') (L : LogLift p C C') (i : Fin n) (hi : i ∈ C.xs)
    (l : Fin n) : C'.logFactor l * partialDeriv C' l (L.Φ (C.coord i)) = L.Φ (C.coord i) * logJacobianMatrix C C' L i l := by
  have hu : L.u i * ↑((L.u_unit i).unit⁻¹) = 1 := (L.u_unit i).mul_val_inv
  have hP := logFactor_mul_partialDeriv_prod C' l (L.a i) (fun m hm => L.a_zero i m hm)
  simp only [logJacobianMatrix, Matrix.of_apply, if_pos hi]
  rw [L.hx i hi, partialDeriv_mul]
  linear_combination (L.u i) * hP -
    (∏ m, C'.coord m ^ L.a i m) * C'.logFactor l * partialDeriv C' l (L.u i) * hu

theorem lift_toRingHom_coord_ne_zero (V : PerfectCompleteValuation p O) (C : StrictLogChart p n S) (C' : StrictLogChart p n S') (L : LogLift p C C')
    (j' : S' →+* WittVector p O) (τ' : Fin n → O) (hL : IsLift V C' j' τ') (i : Fin n) (hi : i ∈ C.xs) :
    j' (L.Φ (C.coord i)) ≠ 0 := by
  have := isDomain V
  rw [L.hx i hi, map_mul, map_prod]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ => ?_) ((L.u_unit i).map j').ne_zero
  by_cases hm : m ∈ C'.xs
  · rw [map_pow]
    apply pow_ne_zero
    obtain ⟨w, hw, he⟩ := hL.1 m hm
    rw [he]
    refine mul_ne_zero (teichmuller_ne_zero ?_) hw.ne_zero
    intro h0
    apply hL.2.1
    apply Finset.prod_eq_zero (Finset.mem_univ m)
    rw [h0, zero_pow]
    exact Nat.one_le_iff_ne_zero.mp (C'.α_pos m hm)
  · rw [L.a_zero i m hm, pow_zero, map_one]
    exact one_ne_zero

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogJacobianMatrix

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogJacobianMatrix MvPowerSeries Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

universe u w w'

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem jacobianDetIsIntrinsic (V : PerfectCompleteValuation p O) (n : ℕ) (S : Type w) (S' : Type w') [CommRing S]
    [CommRing S'] : JacobianDetIsIntrinsic V n S S' := by
  intro C C' L
  have := isDomain V
  refine ⟨(logJacobianMatrix C C' L).det, ?_⟩
  intro j' τ' J' E hL hJ _hE0 hE
  have hc : ∀ i l, coeff (Finsupp.single l 1) (E i) = j' (logJacobianMatrix C C' L i l) := by
    intro i l
    have h := congrArg (coeff (Finsupp.single l 1)) (hE i)
    rw [coeff_single_eq_logFactor_mul_partialDeriv C' j' J' hJ.1 hJ.2 l] at h
    rw [← MvPowerSeries.c_eq_algebraMap, map_add, coeff_C, coeff_C_mul] at h
    simp only [Finsupp.single_eq_zero, one_ne_zero, if_false, zero_add] at h
    by_cases hi : i ∈ C.xs
    · have hν : C.logFactor i = C.coord i := by simp [StrictLogChart.logFactor, hi]
      rw [hν, logFactor_mul_partialDeriv_toRingHom_coord C C' L i hi l, map_mul] at h
      exact (mul_left_cancel₀ (lift_toRingHom_coord_ne_zero V C C' L j' τ' hL i hi) h).symm
    · have hν : C.logFactor i = 1 := by simp [StrictLogChart.logFactor, hi]
      rw [hν, map_one, map_one, one_mul] at h
      rw [← h]
      simp [logJacobianMatrix, hi]
  unfold jacobianDet
  rw [RingHom.map_det]
  congr 1
  ext i l
  simp [hc]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
