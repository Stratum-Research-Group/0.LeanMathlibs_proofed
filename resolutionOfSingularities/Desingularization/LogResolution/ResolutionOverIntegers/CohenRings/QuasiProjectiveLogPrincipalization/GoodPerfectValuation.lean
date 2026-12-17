import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.GoodPerfectValuationExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.AlgClosedPerfectValuationField
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.SeminormPointLiftOfFrobeniusLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.TubeCoveredByUntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.GoodModelExistence
universe u

theorem goodPerfectValuationExistsOfAdmissible (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ]
    [CharP κ p] (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) :
    GoodPerfectValuationExistsOfAdmissible Λ p κ red s t φ := by
  intro hB K _ _ _ B hok
  obtain ⟨O, i1, i2, i3, V, hAC, hF1, hcard⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.existsAlgClosedPerfectValuationField p κ (Λ ⊕ ULift.{u} ℕ)
  have hinf : Infinite (Λ ⊕ ULift.{u} ℕ) :=
    Infinite.of_injective (fun n : ℕ => (Sum.inr (ULift.up n) : Λ ⊕ ULift.{u} ℕ))
      (fun a b h => by simpa using h)
  have h0 : Cardinal.aleph0 ≤ Cardinal.mk (Λ ⊕ ULift.{u} ℕ) := Cardinal.aleph0_le_mk _
  have h1 : Cardinal.mk Λ ≤ Cardinal.mk (Λ ⊕ ULift.{u} ℕ) :=
    Cardinal.mk_le_of_injective (f := (Sum.inl : Λ → Λ ⊕ ULift.{u} ℕ)) Sum.inl_injective
  refine ⟨O, i1, i2, i3, V, hAC, hF1, Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V,
    ⟨h0.trans_lt hcard, h1.trans_lt hcard⟩, ?_⟩
  intro l K' _ _ _ _ X'
  have : FaithfulSMul Λ K' := (faithfulSMul_iff_algebraMap_injective Λ K').2 (by
    rw [IsScalarTower.algebraMap_eq Λ K K']
    exact (algebraMap K K').injective.comp (FaithfulSMul.algebraMap_injective Λ K))
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusFrameHypotheses.tubeCoveredByUntiltPoints_of_boundaryContainsParameters V (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hB)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.seminormPointLiftsToUntiltPoint_of_frobeniusLiftBase Λ p κ red s t φ hB) hAC hF1 X'.F (X'.pEq.trans hok.1)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.BoundaryLocalToricForm.boundaryContainsParameters_frameOverBase (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hB) B.F hok.2.1 X')

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.GoodModelExistence
