import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.PowerSeriesLiftAndJacobian
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LaurentNormSupremum
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

open NNReal Cardinal Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GaussNormGenericPointLaurent Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GaussNormTeichmullerMonomials

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem existsGenericPointLaurent (V : PerfectCompleteValuation p O) (n : ℕ) : ExistsGenericPointLaurent V n := by
  intro π₀ ρ h l ι Fs hπ hρ hρ1 hcard
  have hT := card_sigma_lt_card_resClasses V (fun i => (Fs i).support) hcard
  obtain ⟨ε, ψ, hψ, hr, hgen⟩ := ChartDistanceProperties.existsGenericPoint V n π₀ ρ h (Σ i, ↥(Fs i).support)
    (fun t => Fs t.1 t.2.1) hπ hρ hρ1 hT
  have hd : IsDistinguished V (ψ (distinguishedPowerSeries π₀ h)) := by
    rw [map_distinguishedPowerSeries]
    exact isDistinguishedSubTeichmuller V π₀ (ψ h) hπ
  obtain ⟨γ, hγ⟩ := exists_common_untiltNorm_sum_eq_sup (ChartDistanceProperties.untiltNormIsValuation V) hd (fun i => (Fs i).support)
    (fun i J => ψ (Fs i J)) hcard
  refine ⟨ε, ψ, γ, hψ, hr, fun i => ?_⟩
  exact (hγ i).trans (Finset.sup_congr rfl fun J hJ => hgen ⟨i, J, hJ⟩)

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
