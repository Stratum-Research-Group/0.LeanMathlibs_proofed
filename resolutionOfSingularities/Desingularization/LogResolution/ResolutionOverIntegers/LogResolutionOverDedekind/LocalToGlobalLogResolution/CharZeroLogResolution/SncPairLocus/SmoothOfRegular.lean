import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.AdmissibleSequencePropositions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CharZeroCompleteIntersection.HironakaSingleBlowup
open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

theorem smoothOfRegularOfCharZero : SmoothOfRegularOfCharZero.{u} := by
  intro k _ _ X f _ hreg
  have : LocallyOfFinitePresentation f := inferInstance
  rw [← Scheme.Hom.smoothLocus_eq_top_iff]
  refine top_le_iff.mp fun x _ => ?_
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.regularPointIsSmoothCharZero k X f x (hreg x)

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction
