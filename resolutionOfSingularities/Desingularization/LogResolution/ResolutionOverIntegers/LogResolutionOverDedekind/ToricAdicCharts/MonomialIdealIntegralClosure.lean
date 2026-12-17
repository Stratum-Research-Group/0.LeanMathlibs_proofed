import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.MonomialIdealIntegralClosure
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.MonomialIntegralClosure
universe u

theorem monomialIdealIntegralClosureEq_of_chartMonomialProperties (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (hTM : ChartMonomialProperties Λ) : MonomialIdealIntegralClosureEq Λ := by
  intro p _ κ _ _ red ee m₀ sb t ph hBd K _ _ _ A r Q e α β hpu hT hch R hR hα E hE
  have hB : ChartAxioms Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hBd
  have hI : IntegralClosureProperties Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.integralClosureProperties Λ hBd
  obtain ⟨S0, hS0, -⟩ := hT.toric.1.exists_minimal_closure_eq
  have hsat := hT.toric.2.1
  obtain ⟨hA, hV, -, -, hEm, -, hG⟩ := hTM p κ red ee m₀ sb t ph hBd K A Q e α β hpu hT R hR hα
  have hAR : A ≤ R := by
    obtain ⟨P, -, rfl⟩ := hR
    intro x hx
    exact Algebra.subset_adjoin (Or.inl hx)
  have hQR : ∀ a ∈ Q, unitMonomial e a ∈ R := fun a ha => hAR (hT.emem a ha)
  obtain ⟨hloc, hnorm, -⟩ := hB.pt ⟨A, hch, hR⟩
  obtain ⟨m, g, hg⟩ : ∃ (m : ℕ) (g : Fin m → Fin r → ℤ), AddSubmonoid.closure (Set.range g) = Q := by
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
  exact Set.Subset.antisymm (idealIntegralClosure_subset_monomialSpanOfSet_integralClosureExponents hB hI hloc hnorm e g hQR hsat hA hV hEm hG E hE) (monomialSpanOfSet_integralClosureExponents_subset hI e g hQR E hE)

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts
