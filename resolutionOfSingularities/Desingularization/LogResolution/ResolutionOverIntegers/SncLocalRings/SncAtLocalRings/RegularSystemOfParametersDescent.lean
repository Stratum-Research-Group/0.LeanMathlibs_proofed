import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.WindowDictionaries.PrimeFieldWindowSupply
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.ZeroSectionNeighborhoods.TiltFramePointCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CoherentTiltPairs
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.StrictNormalCrossingsDescent
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallTransportProperties
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LevelWindowDefs
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogBlowupProperties
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.DimensionFormula
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.CoordinateEvaluation
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.LocalizedUntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ValuativePoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.VarietyProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IntegralClosureProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.GradingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafProperties
import Desingularization.LogResolution.LogChartAlgebra.LocalizationAxioms
import Desingularization.LogResolution.LogChartAlgebra.GradedCharts
import Desingularization.LogResolution.LocalPrincipalization.MonomialSubmodules
import Desingularization.LogResolution.LogChartAlgebra.ChartGrading
import Desingularization.LogResolution.LogChartAlgebra.NormalVarieties
import Desingularization.LogResolution.LogChartAlgebra.LocalizationAxiomsOfCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.PrincipalSncIffRegularMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RegularityOfSncCharts
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.PolynomialLocalizationProperties
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.PolynomialLocalization
namespace Desingularization.LogResolution.ExistenceOfResolution

namespace LocalDescent.RegularLocalRings.RegularSystemsOfParameters.Descent

open IsLocalRing

theorem isPartOfRegularSystemOfParameters_of_span_eq_maximalIdeal {R : Type*} [CommRing R] [IsRegularLocalRing R] {m : ℕ} (z : Fin m → R)
    (hspan : Ideal.span (Set.range z) = maximalIdeal R) (hdim : ringKrullDim R = m) : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters z := by
  have hzm : ∀ i, z i ∈ maximalIdeal R := fun i => hspan ▸ Ideal.subset_span ⟨i, rfl⟩
  refine ⟨hzm, ?_⟩
  apply linearIndependent_of_top_le_span_of_card_eq_finrank
  · have h1 : Submodule.span R (Set.range (fun i => (⟨z i, hzm i⟩ : maximalIdeal R))) = ⊤ := by
      apply Submodule.map_injective_of_injective (maximalIdeal R).injective_subtype
      rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp]
      exact hspan
    have h2 := (IsLocalRing.CotangentSpace.span_image_eq_top_iff (R := R)).2 h1
    rw [← Set.range_comp] at h2
    exact h2.ge
  · rw [Fintype.card_fin]
    have h := (IsRegularLocalRing.iff_finrank_cotangentSpace (R := R)).1 inferInstance
    rw [hdim] at h
    exact_mod_cast h.symm

end LocalDescent.RegularLocalRings.RegularSystemsOfParameters.Descent

end Desingularization.LogResolution.ExistenceOfResolution
