import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ChartLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ClosedMoveCenterCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.UntiltTubeBoundaryTube
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.UntiltPointSeminorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedMoveCenterChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartLocalization (le_localizationAt exists_mul_eq_of_mem_localizationAt isUnitIn_localizationAt)
universe u

variable (k : Type u) [CommRing k]

theorem closedMoveCenterLocalizationOfRegular [IsLocalRing k] (hF : ValuativePointProperties k) (hC : ExistsChartContainingClosedMoveCenters k) : GaussPointExistence.ClosedMoveCenterIsLocalizationOfRegular k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red e mt s t φ hW hac hCy F₀ N l X' hb hbig P hP
  obtain ⟨A, hA, hAX, hcm⟩ := hC K K' p O V κ red e mt s t φ hW hac hCy F₀ N l X' hb hbig P hP
  have cen : ∀ Q, IsMove (some N) X' P Q false → ∀ R ∈ X'.F.X, IsCenter Q R →
      ∃ q : Ideal A, q.IsPrime ∧ R = localizationAt A q := fun Q hQ R hR hc => by
    obtain ⟨R₀, hR₀, hc₀⟩ := hcm Q hQ
    obtain ⟨w, hw⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.untiltPointHasSeminorm k t K' p O V hCy Q
    have hRe : R = R₀ :=
      hF.cen_uniq X'.F.var hR (hAX hR₀) ((GaussPoint.isCenter_iff_isCenteredAt hw).1 hc) ((GaussPoint.isCenter_iff_isCenteredAt hw).1 hc₀)
    rw [hRe]
    exact hR₀
  have key : ∀ a : A, GaussPointExistence.IsRegularOnClosedMoves V N X' P (a : K') := fun a Q hQ R hR hc => by
    obtain ⟨q, -, rfl⟩ := cen Q hQ R hR hc
    exact le_localizationAt A q a.2
  refine ⟨fun Q hQ R hR hc f hf => ?_, fun x => ?_⟩
  · obtain ⟨q, hq, rfl⟩ := cen Q hQ R hR hc
    obtain ⟨a, s, hs, hfs⟩ := exists_mul_eq_of_mem_localizationAt A q hq hf
    exact ⟨a, s, key a, key s, isUnitIn_localizationAt A q hs, hfs⟩
  · obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA.2.1 x
    exact ⟨a, b, key ⟨a, ha⟩, key ⟨b, hb⟩, hb0, div_mul_cancel₀ a hb0⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedMoveCenterChart
