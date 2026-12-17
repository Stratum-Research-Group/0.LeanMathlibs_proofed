import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.AbhyankarInequality.AbhyankarInequality
import Desingularization.LogResolution.AbhyankarInequality.ValuedFieldProperties
import Desingularization.LogResolution.AbhyankarInequality.SpectralValuation
import Desingularization.LogResolution.AbhyankarInequality.SemilinearMaps
import Desingularization.LogResolution.LocalMonomialization.LocalMonomialization
import Desingularization.LogResolution.LocalMonomialization.ValuationCharts
import Desingularization.LogResolution.AbhyankarInequality.StableDiscs
import Desingularization.LogResolution.AbhyankarInequality.HenselizationBasicProperties
import Desingularization.LogResolution.AbhyankarInequality.HenselNewton
import Desingularization.LogResolution.AbhyankarInequality.IsometricConjugates
import Desingularization.LogResolution.AbhyankarInequality.RankTrdegRestrict
open scoped NNReal

universe u
namespace Desingularization.LogResolution.Henselization.HenselizationAndApproximation

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  {w : Valuation Ω ℝ≥0}

theorem henselizationBasicProperties (hw : IsTrivialOn k Ω w) : HenselizationBasicProperties k Ω w := henselizationBasicProperties_of_isTrivialOn hw
theorem newtonPolygonRootCount (hw : IsTrivialOn k Ω w) : NewtonPolygonRootCount Ω w := newtonPolygonRootCount_of_isTrivialOn hw
theorem isometricConjugatesHenselianUp (hw : IsTrivialOn k Ω w) : IsometricConjugatesHenselianUp k Ω w := isometricConjugatesHenselianUp_of_isTrivialOn hw

variable (p : ℕ) [Fact p.Prime] [CharP k p]
include p

theorem henselizationHasIsometricConjugates (hw : IsTrivialOn k Ω w) : HenselizationHasIsometricConjugates k Ω w := henselizationHasIsometricConjugates_of_isTrivialOn (p := p) hw (henselizationBasicProperties hw)
theorem henselNewtonOneVariable (hw : IsTrivialOn k Ω w) : HenselNewtonOneVariable k Ω w :=
  Desingularization.LogResolution.Henselization.henselNewtonOneVariable hw (henselizationBasicProperties hw) (newtonPolygonRootCount hw) (henselizationHasIsometricConjugates p hw)
theorem powerApproximationOfStableDiscs (hw : IsTrivialOn k Ω w) : LocalMonomialization.PowerApproximationOfStableDiscs k Ω w p := powerApproximationOfStableDiscs_of_isTrivialOn hw

end Desingularization.LogResolution.Henselization.HenselizationAndApproximation
