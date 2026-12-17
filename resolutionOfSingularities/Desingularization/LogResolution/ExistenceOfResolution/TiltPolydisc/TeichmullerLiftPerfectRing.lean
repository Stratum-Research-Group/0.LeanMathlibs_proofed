import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.TeichmullerLift
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltNormApproximation
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltNormApproximationSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLiftPerfectRing
section
universe u w

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.exists_unique_teichmuller_lift_of_perfectRing (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Type w) [CommRing S] : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUniqueTeichmullerLiftOfPerfectRing.{u, w} p n S :=
  fun R _ _ _ C τ => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.exists_unique_teichmuller_lift (p := p) (O := R) n S C τ

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLiftPerfectRing
