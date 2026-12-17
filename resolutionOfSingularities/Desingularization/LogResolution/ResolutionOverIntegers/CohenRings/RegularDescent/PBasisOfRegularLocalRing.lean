import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.ExcellenceHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PBasis
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.KunzRegularity
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisTheorems
open IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

namespace PBasisLocalization

variable {p : ℕ}

theorem isPBasisOfRing_of_isPBasis {R : Type u} [CommRing R] {d : ℕ} {t : Fin d → R}
    (ht : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p t) : IsPBasisOfRing p t := by
  intro f
  obtain ⟨c, hc, hu⟩ := ht f
  refine ⟨c, ?_, fun a ha => hu a ?_⟩
  · rw [hc]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · rw [ha]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end PBasisLocalization

theorem pBasisOfRegularLocalRing (p : ℕ) [Fact p.Prime] : PBasisOfRegularLocalRing.{u} p := by
  intro κ R _ _ _ _ _ _ _ d c u W h
  have hF : (frobenius R p).Finite := by
    have := h.eft
    exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers.KunzTheorem.FrobeniusPushforwardFiniteness.frobenius_finite_of_essFiniteType (p := p) (A := κ) (B := R) h.ffin
  have hW : IsPBasisOfRing p (fun j => residue R (W j)) :=
    (isPBasisOfRing_iff_isPBasisOverPthPowers _).2 ⟨frobenius_inj _ p, h.pbasis⟩
  have hdim : ringKrullDim R = (d : WithBot ℕ∞) := by
    rw [h.dim]; rfl
  exact PBasisLocalization.isPBasisOfRing_of_isPBasis (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties.isPBasisRegularParamsAppendResidueLift (p := p) R h.reg hF d c u W h.rsop.symm hdim
    (FlatnessAndRegularity.KunzRegularity.isPBasis_of_isPBasisOfRing hW))

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
