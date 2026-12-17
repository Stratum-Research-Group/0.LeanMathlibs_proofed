import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondsIffInBall.ConstantCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltNormTeichmullerDifference
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SameCenterUnderTilt.CoordinateNonvanishing
section

open NNReal

universe u w

variable {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

variable {n : ℕ} {S : Type w} [CommRing S] (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SameCenterUnderTilt.coord_ne_zero_of_tiltUniformizer_ne_zero {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {τ : S →+* O} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C τ ≠ 0) {i : Fin n} (hi : i ∈ C.xs) :
    τ (C.coord i) ≠ 0 := by
  intro h0
  apply h
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [h0]
  have hpos := C.α_pos i hi
  exact zero_pow (by omega)

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SameCenterUnderTilt.CoordinateNonvanishing
