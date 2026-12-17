import Mathlib
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BlowupChartHypotheses

theorem exists_isPrime_comap_quotient_mk_eq {R : Type u} [CommRing R] (I J : Ideal R) [J.IsPrime] (hk : I ≤ J) :
    ∃ Q : Ideal (R ⧸ I), Q.IsPrime ∧ Q.comap (Ideal.Quotient.mk I) = J := by
  have hker : RingHom.ker (Ideal.Quotient.mk I) ≤ J := by
    rw [Ideal.mk_ker]
    exact hk
  refine ⟨Ideal.map (Ideal.Quotient.mk I) J,
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker, ?_⟩
  exact (Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective J).trans
    (sup_eq_left.2 hker)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BlowupChartHypotheses
