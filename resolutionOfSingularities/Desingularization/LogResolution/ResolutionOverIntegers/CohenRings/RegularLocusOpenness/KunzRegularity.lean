import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.ExcellenceHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularFormalFibers.FrobeniusPushforward.PBasisRegularity
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity

namespace KunzRegularity

theorem isPBasis_of_isPBasisOfRing {p : ℕ} {R : Type u} [CommRing R] {d : ℕ} {t : Fin d → R}
    (ht : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsPBasisOfRing p t) : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p t := by
  intro f
  obtain ⟨c, hc, hu⟩ := ht f
  refine ⟨c, ?_, fun a ha => hu a ?_⟩
  · rw [hc]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · rw [ha]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end KunzRegularity

theorem kunzRegularity (p : ℕ) [Fact p.Prime] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.KunzRegularity.{u} p := by
  intro R _ _ _ d t ht P _
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers.KunzTheorem.FrobeniusPushforwardFiniteness.isRegularLocalRing_localization_of_isPBasis (p := p) (KunzRegularity.isPBasis_of_isPBasisOfRing ht) P

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity
