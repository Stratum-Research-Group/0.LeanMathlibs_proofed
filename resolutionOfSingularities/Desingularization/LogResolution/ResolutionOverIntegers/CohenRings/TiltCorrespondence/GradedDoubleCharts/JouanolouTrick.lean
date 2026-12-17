import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.JouanolouTrick
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.NoetherianAffineReplacement
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
universe u

theorem jouanolouAffineReplacement_iff_jouanolouTrick (Λ : Type u) [CommRing Λ] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.JouanolouAffineReplacement Λ ↔ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JouanolouTrick Λ := Iff.rfl

theorem noetherianAffineReplacement_of_isNoetherianRing (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] : NoetherianAffineReplacement Λ :=
  (jouanolouAffineReplacement_iff_jouanolouTrick Λ).2 (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.jouanolouTrickNoetherian Λ)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
