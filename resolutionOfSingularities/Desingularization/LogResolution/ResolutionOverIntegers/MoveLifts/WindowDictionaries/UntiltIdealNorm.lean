import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.WindowDictionaries.PowerMatchedWindowDictionary
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LevelWindowDefs
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.GaussNormOfMoves
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.SeminormIntegerSubalgebra
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.GradedPieceMonomials
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.UntiltPoint

def BlowupModelSeparated (k : Type u) [CommRing k] : Prop :=
  ∀ (K' : Type u) [Field K'] [Algebra k K'] (j : ℕ) (F : EquivariantBoundaryVariety k K' j) (W : PointSpace k K'), F.IsBlowupModel W →
    ∀ R ∈ W, ∀ R' ∈ W, ∀ O : Subalgebra k K', (∀ x : K', x ∈ O ∨ x⁻¹ ∈ O) → Dominates O R → Dominates O R' →
      R = R'

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries
