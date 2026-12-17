import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.RegularSystemOfParameters
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.RegularQuotientOfLinearIndependent
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedOfRegular
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.PrimeAfterLocalization
section
section
open IsLocalRing
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.exists_localizationAway_map_isPrime {S : Type u} [CommRing S] [IsNoetherianRing S] (J z : Ideal S) [z.IsPrime]
    {D : Type u} [CommRing D] [IsDomain D] (φ : S →+* D) (hJ : J ≤ RingHom.ker φ)
    (hsat : ∀ s ∈ RingHom.ker φ, ∃ u ∉ z, u * s ∈ J) (hJz : J ≤ z) :
    ∃ h ∉ z, ∀ g ∉ z, (J.map (algebraMap S (Localization.Away (h * g)))).IsPrime := by
  classical
  have hzP : z.IsPrime := ‹z.IsPrime›
  have hPz : RingHom.ker φ ≤ z := by
    intro s hs
    obtain ⟨u, hu, hus⟩ := hsat s hs
    exact (hzP.mem_or_mem (hJz hus)).resolve_left hu
  obtain ⟨G, hG⟩ := (IsNoetherian.noetherian (RingHom.ker φ) : (RingHom.ker φ).FG)
  have hGm : ∀ g ∈ G, g ∈ RingHom.ker φ := fun g hg => hG ▸ Submodule.subset_span hg
  choose! uu huu huuJ using fun g (hg : g ∈ G) => hsat g (hGm g hg)
  have hprodz : (∏ g ∈ G, uu g) ∉ z := by
    intro hmem
    obtain ⟨g, hg, hgz⟩ := Ideal.IsPrime.prod_mem_iff.1 hmem
    exact huu g hg hgz
  refine ⟨∏ g ∈ G, uu g, hprodz, ?_⟩
  intro g0 hg0
  set h := (∏ g ∈ G, uu g) * g0
  have hhz : h ∉ z := by
    intro hmem
    rcases hzP.mem_or_mem hmem with h1 | h1
    · exact hprodz h1
    · exact hg0 h1
  have hdisj : Disjoint (Submonoid.powers h : Set S) (RingHom.ker φ : Set S) := by
    rw [Set.disjoint_left]
    rintro _ ⟨k, rfl⟩ hk
    exact hhz (hzP.mem_of_pow_mem k (hPz hk))
  have hprime : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  have hEq : J.map (algebraMap S (Localization.Away h)) =
      (RingHom.ker φ).map (algebraMap S (Localization.Away h)) := by
    refine le_antisymm (Ideal.map_mono hJ) ?_
    rw [← hG, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨g, hg, rfl⟩
    have hunit : IsUnit (algebraMap S (Localization.Away h) (uu g)) := by
      have hdvd : uu g ∣ h := Dvd.dvd.mul_right (Finset.dvd_prod_of_mem _ hg) _
      exact isUnit_of_dvd_unit (map_dvd _ hdvd) (IsLocalization.Away.algebraMap_isUnit h)
    obtain ⟨w, hw⟩ := hunit.exists_left_inv
    have hrw : algebraMap S (Localization.Away h) g =
        w * algebraMap S (Localization.Away h) (uu g * g) := by
      rw [map_mul, ← mul_assoc, hw, one_mul]
    rw [SetLike.mem_coe, hrw]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (huuJ g hg))
  rw [hEq]
  exact IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers h) _ _ hprime hdisj

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.PrimeAfterLocalization
