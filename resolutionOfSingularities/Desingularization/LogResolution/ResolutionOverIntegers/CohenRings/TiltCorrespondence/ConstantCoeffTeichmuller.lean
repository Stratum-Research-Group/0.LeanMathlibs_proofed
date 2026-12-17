import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.RingHomExtModNilpotent
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondsIffInBall end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondsIffInBall
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.CorrespondenceIffNearTeichmullerLift
open  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.CorrespondenceIffNearTeichmullerLift

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  NNReal

universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.CorrespondenceIffNearTeichmullerLift.constantCoeff_teichmuller (a : O) :
    WittVector.constantCoeff (WittVector.teichmuller p a) = a := by
  rw [WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.CorrespondenceIffNearTeichmullerLift.constantCoeff_natCast_prime : WittVector.constantCoeff (p : WittVector p O) = 0 := by
  rw [map_natCast, CharP.cast_eq_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.CorrespondenceIffNearTeichmullerLift.exists_eq_prime_mul_of_constantCoeff_eq_zero (x : WittVector p O) (hx : WittVector.constantCoeff x = 0) :
    ∃ y : WittVector p O, x = (p : WittVector p O) * y := by
  have hmem : x ∈ RingHom.ker (WittVector.constantCoeff : WittVector p O →+* O) := hx
  rw [WittVector.ker_constantCoeff, Ideal.mem_span_singleton] at hmem
  obtain ⟨y, hy⟩ := hmem
  exact ⟨y, hy⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.CorrespondenceIffNearTeichmullerLift.isUnit_of_valuation_constantCoeff_eq_one (V : PerfectCompleteValuation p O) (y : WittVector p O)
    (h : V.v (WittVector.constantCoeff y) = 1) :
    IsUnit y := by
  have hc : IsUnit (y.coeff 0) := by
    apply isUnit_of_dvd_one
    apply V.dvd_of_le
    rw [← WittVector.constantCoeff_apply, h, map_one]
  obtain ⟨u, hu⟩ := hc
  exact (WittVector.mkUnit hu.symm).isUnit

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.CorrespondenceIffNearTeichmullerLift
