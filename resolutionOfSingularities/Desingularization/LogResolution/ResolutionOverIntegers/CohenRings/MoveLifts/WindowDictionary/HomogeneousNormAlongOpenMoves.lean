import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.BoundaryIdealNormPositivity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.ModelSeparation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.UntiltPointSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.HomogeneousNormOfSeparated
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.MoveInvariantSeminorm

theorem coordinateValuesPos (k : Type u) [CommRing k] : TubePointCoordinatePos k := by
  intro K K' _ _ _ _ _ _ F₀ l X' p _ O _ _ _ Vp _ t W hW P hP i
  obtain ⟨J, -, rfl⟩ := hW
  obtain ⟨hPX, h1, ⟨R, hR, hc⟩, -⟩ := hP
  obtain ⟨R0, hR0, -, -, -, -, -, -, hdom⟩ := hR
  have hc0 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R0 := by
    refine ⟨hdom.1.trans hc.1, fun f hf => ⟨(hc.2 f (hdom.1 hf)).1, ?_⟩⟩
    constructor
    · intro hlt hu
      exact ((hc.2 f (hdom.1 hf)).2.1 hlt) ⟨hdom.1 hf, hu.2.1, hdom.1 hu.2.2⟩
    · intro hn
      exact (hc.2 f (hdom.1 hf)).2.2 (hdom.2 ⟨hf, hn⟩).2
  let w := UntiltPointSubalgebra.toLocalSeminorm (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp) P
  have hw : w ∈ X'.F.tube X'.F.X := ⟨hPX, h1, R0, hR0, hc0⟩
  obtain ⟨-, w₀, -, hw₀, hcond⟩ := (X'.tube w).1 hw
  exact X'.vpos _ _ (idealNorm_boundaryIdeal_pos_of_mem_tube F₀ hw₀) hcond i

theorem homogeneousNormConstAlongOpenMoves (k : Type u) [CommRing k] : HomogeneousNormConstAlongOpenMoves k :=
  homogeneousNormConstAlongOpenMoves_of_separated k (modelsSeparated k) (coordinateValuesPos k)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
