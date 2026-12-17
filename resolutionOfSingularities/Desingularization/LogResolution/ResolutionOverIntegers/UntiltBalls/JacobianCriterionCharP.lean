import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.PMinorOfCotangentIndependence
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

theorem jacobianCriterion_of_charP : CotangentIndependentIffPDerivationMinorCharP := by
  intro p _ N c F G z _ hF hG hpz
  exact ⟨DerivationPartialDerivatives.pMinorOut_of_indepAt hpz hF hG, DerivationPartialDerivatives.indepAt_of_pMinorOut hpz hF hG⟩

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
