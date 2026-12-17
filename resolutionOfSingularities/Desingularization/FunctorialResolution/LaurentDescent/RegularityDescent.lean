import Desingularization.FunctorialResolution.LocalCanonicalChains
import Desingularization.FunctorialResolution.LaurentDescent.ExtendedPrime
import Desingularization.FunctorialResolution.LaurentDescent.LaurentCharts
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.LaurentDescent

open AddMonoidAlgebra

theorem normalized_regularity_descends_from_laurent : Desingularization.FunctorialResolution.RegularOverDescendsFromLaurent.{u} := by
  intro R₀ _ _ n J t h j hj Qp ht
  
  let C := normalizedBlowupChart J j
  let e := laurentChartEquiv n J j
  let Q : Ideal C := Qp.asIdeal
  let P : Ideal (MultiLaurent C n) := extendedPrime Q n
  let Qp' : PrimeSpectrum (normalizedBlowupChart (J.map (algebraMap R₀ (MultiLaurent R₀ n)))
      (algebraMap R₀ (MultiLaurent R₀ n) j)) :=
    ⟨P.comap (e.symm : _ →+* MultiLaurent C n), Ideal.comap_isPrime _ _⟩
  have hj' : algebraMap R₀ (MultiLaurent R₀ n) j ∈ J.map (algebraMap R₀ (MultiLaurent R₀ n)) :=
    Ideal.mem_map_of_mem _ hj
  have ht' : algebraMap (MultiLaurent R₀ n) _ (algebraMap R₀ (MultiLaurent R₀ n) t) ∈ Qp'.asIdeal := by
    show e.symm _ ∈ P
    rw [← laurentChartEquiv_algebraMap n J j t]
    change e.symm (e _) ∈ P
    rw [RingEquiv.symm_apply_apply]
    exact Ideal.mem_map_of_mem _ ht
  have hreg := h _ hj' Qp' ht'
  have hM : (Qp'.asIdeal.primeCompl).map (e.symm : _ →* MultiLaurent C n) = P.primeCompl := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      refine ⟨e x, ?_, ?_⟩
      · show e.symm (e x) ∉ P
        rw [RingEquiv.symm_apply_apply]
        exact hx
      · exact RingEquiv.symm_apply_apply e x
  haveI : IsRegularLocalRing (Localization.AtPrime P) :=
    IsRegularLocalRing.of_ringEquiv
      (IsLocalization.ringEquivOfRingEquiv (M := Qp'.asIdeal.primeCompl) (T := P.primeCompl)
        (Localization.AtPrime Qp'.asIdeal) (Localization.AtPrime P) e.symm hM)
  exact isRegularLocalRing_of_extendedPrime Q n

end Desingularization.FunctorialResolution.LaurentDescent
