import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ExistsAdmissibleUntiltField
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.AlgClosedPerfectValuationField
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.AdmissibleUntiltField
universe u

theorem existsAdmissibleUntiltField (p : ℕ) [Fact p.Prime] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ExistsAdmissibleUntiltField.{u} p := by
  intro Λ _ _ κ _ _ red e m s t φ _
  obtain ⟨O, i1, i2, i3, V, hAC, hF1, hcard⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.existsAlgClosedPerfectValuationField p κ (Λ ⊕ ULift.{u} ℕ)
  have hinf : Infinite (Λ ⊕ ULift.{u} ℕ) :=
    Infinite.of_injective (fun n : ℕ => (Sum.inr (ULift.up n) : Λ ⊕ ULift.{u} ℕ))
      (fun a b h => by simpa using h)
  have h0 : Cardinal.aleph0 ≤ Cardinal.mk (Λ ⊕ ULift.{u} ℕ) := Cardinal.aleph0_le_mk _
  have h1 : Cardinal.mk Λ ≤ Cardinal.mk (Λ ⊕ ULift.{u} ℕ) :=
    Cardinal.mk_le_of_injective (f := (Sum.inl : Λ → Λ ⊕ ULift.{u} ℕ)) Sum.inl_injective
  exact ⟨O, i1, i2, i3, V, hAC, hF1, Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V,
    ⟨h0.trans_lt hcard, h1.trans_lt hcard⟩⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.AdmissibleUntiltField
