import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.IntegralClosureExponents
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.IntegralClosureExponents
universe u

theorem integralClosureMonomialIdealOnChart_of_chartMonomialExpansion (k : Type u) [CommRing k] (hB : ChartAxioms k) (hI : IntegralClosureProperties k) : ChartMonomialExpansionProperties k → IntegralClosureMonomialIdealOnChart k := by
  intro hTM K _ _ _ A p r Q e α β hp hpu hT hch R hR hα E hE
  obtain ⟨S0, hS0, -⟩ := hT.toric.1.exists_minimal_closure_eq
  have hsat := hT.toric.2.1
  obtain ⟨hA, hV, -, -, hEm, -, hG⟩ := hTM K A p Q e α β hp hpu hT R hR hα
  have hAR : A ≤ R := by
    obtain ⟨P, -, rfl⟩ := hR
    intro x hx
    exact Algebra.subset_adjoin (Or.inl hx)
  have hQR : ∀ a ∈ Q, unitMonomial e a ∈ R := fun a ha => hAR (hT.emem a ha)
  obtain ⟨hloc, hnorm, -⟩ := hB.pt ⟨A, hch, hR⟩
  obtain ⟨m, g, hg⟩ : ∃ (m : ℕ) (g : Fin m → Fin r → ℤ),
      AddSubmonoid.closure (Set.range g) = Q := by
    refine ⟨S0.card, fun i => (S0.equivFin.symm i : Fin r → ℤ), ?_⟩
    rw [← hS0]
    congr 1
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact (S0.equivFin.symm i).2
    · intro hx
      exact ⟨S0.equivFin ⟨x, hx⟩, by simp⟩
  subst hg
  exact Set.Subset.antisymm (idealIntegralClosure_subset_span_integralClosureExponents hB hI hloc hnorm e g hQR hsat hA hV hEm hG E hE)
    (monomialSpanOfSet_integralClosureExponents_subset hI e g hQR E hE)

theorem integralClosureMonomialIdealOnChart_powerSeriesBaseRing (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] : ChartMonomialExpansionProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) → IntegralClosureMonomialIdealOnChart (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) :=
  integralClosureMonomialIdealOnChart_of_chartMonomialExpansion _ (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.chartAxioms p) (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.integralClosureProperties p)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
