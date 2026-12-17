import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondsIffInBall.ConstantCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.SupremumUntiltNormOnBall
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupNormOnBall.SameCenterOfCongruence
section
open NNReal
universe u

variable {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

variable (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)

section
variable {n : ℕ} {S : Type u} [CommRing S]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupNormOnBall.hasSameCenter_of_sub_mem_span {j j' : S →+* WittVector p O} {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ)
    (h : ∀ s, j' s - j s ∈ Ideal.span {ξ}) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V j j' := by
  intro s
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 (h s)
  obtain ⟨a, w, ha, -, he⟩ := hξ
  rw [← hz, he]
  simp only [map_mul, map_add, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondsIffInBall.constantCoeff_teichmuller, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondsIffInBall.constantCoeff_natCast_prime, zero_mul, add_zero]
  exact (mul_le_of_le_one_left' (V.le_one _)).trans_lt ha

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupNormOnBall.SameCenterOfCongruence
