import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondsIffInBall.UnramifiedUniqueness
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondsIffInBall.ConstantCoefficients
section

open NNReal

universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondsIffInBall.constantCoeff_teichmuller (a : O) : WittVector.constantCoeff (WittVector.teichmuller p a) = a := by
  rw [WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondsIffInBall.constantCoeff_natCast_prime : WittVector.constantCoeff (p : WittVector p O) = 0 := by
  rw [map_natCast, CharP.cast_eq_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondsIffInBall.exists_eq_prime_mul_of_constantCoeff_eq_zero (x : WittVector p O) (hx : WittVector.constantCoeff x = 0) :
    ∃ y : WittVector p O, x = (p : WittVector p O) * y := by
  have hmem : x ∈ RingHom.ker (WittVector.constantCoeff : WittVector p O →+* O) := hx
  rw [WittVector.ker_constantCoeff, Ideal.mem_span_singleton] at hmem
  obtain ⟨y, hy⟩ := hmem
  exact ⟨y, hy⟩

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondsIffInBall.ltOneIdeal (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) : Ideal O where
  carrier := {c | V.v c < 1}
  add_mem' := fun ha hb => V.v.map_add_lt ha hb
  zero_mem' := by simp
  smul_mem' := fun c x hx => by
    show V.v (c * x) < 1
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) (V.le_one c)) hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondsIffInBall.isUnit_of_valuation_constantCoeff_eq_one (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (y : WittVector p O)
    (h : V.v (WittVector.constantCoeff y) = 1) :
    IsUnit y := by
  have hc : IsUnit (y.coeff 0) := by
    apply isUnit_of_dvd_one
    apply V.dvd_of_le
    rw [← WittVector.constantCoeff_apply, h, map_one]
  obtain ⟨u, hu⟩ := hc
  exact (WittVector.mkUnit hu.symm).isUnit

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondsIffInBall.ConstantCoefficients
