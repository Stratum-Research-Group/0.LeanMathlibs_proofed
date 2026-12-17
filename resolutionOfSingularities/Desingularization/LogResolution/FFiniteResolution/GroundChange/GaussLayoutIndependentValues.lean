import Desingularization.LogResolution.FFiniteResolution.GroundChange.NotWoundOfGaussLayout
import Desingularization.LogResolution.FFiniteResolution.GroundChange.GroundTies
universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis

theorem gaussAndValueIndependence_of_groundFrame {p : ℕ} {K : Type u} [Field K] {v : Valuation K NNReal} {G : Ground p K v} {n : ℕ}
    {t : Fin n → K} {s e' : ℕ} (h : GroundFrame p G t s e') : GaussAndValueIndependence p G t s e' := by
  obtain ⟨e0, d0, r, h1, h2, -, -, hG, h6⟩ := h.lay6
  exact ⟨e0, d0, r, h1, h2, hG, h6⟩

theorem existsGaussLayoutIndependentValues (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] : ExistsGaussLayoutIndependentValues k p :=
  existsGaussLayoutIndependentValues_of_groundFrame (k := k) (p := p) fun _ _ _ _ _ _ _ _ h => gaussAndValueIndependence_of_groundFrame h

theorem notWoundAtLastCoordinate (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] : NotWoundAtLastCoordinate k p :=
  notWoundAtLastCoordinate_of_existsGaussLayoutValues k p (existsGaussLayoutIndependentValues k p)

theorem notWoundAtEnd_zmod (p : ℕ) [Fact p.Prime] : Desingularization.LogResolution.DeckTransformations.NotWoundAtEnd (ULift.{u} (ZMod p)) p :=
  Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GroundFrameCorrespondence.notWoundAtEnd_of_notWoundAtLastCoordinate (ULift.{u} (ZMod p)) p (notWoundAtLastCoordinate (ULift.{u} (ZMod p)) p)

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
